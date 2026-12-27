import DOF

open DOF
namespace H15
variable {V A X I : Type}

-- Истории порождаются переходами. Разные головы не могут дать один путь.
theorem distinctPaths (m : Model V A) (k : Nat) (v : V) : (paths m k v).Nodup := by
  induction k generalizing v with
  | zero => simp [paths]
  | succ k ih =>
    rw [paths, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      exact (ih (m.next v a)).imp (fun h e => h (List.cons.inj e).2)
    · apply (m.unique v).imp
      intro a b ne x hx y hy eq
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
      exact ne (List.cons.inj eq).1

def profile (m : Model V A) (n : Nat) (v : V) : Profile (Fin (n+1)) (List A) :=
  ⟨fun t => paths m t.val v, fun t => distinctPaths m t.val v⟩

def endAt (m : Model V A) (v : V) (h : List A) := h.foldl m.next v

-- Передаётся тест действия, а не свойство решения. Смотрим на следующий такт.
def live (m : Model V A) (test : I → A → Bool) (i : I) (v : V) :=
  (m.menu v).any (test i)

def NoCollapse (m : Model V A) (test : I → A → Bool) (n : Nat) (v : V) :=
  ∀ t : Fin (n+1), ∀ h ∈ paths m t.val v, ∀ i, live m test i (endAt m v h) = true

-- Равносильная проверка через каждый префикс и каждого преемника.
theorem localSafety (m : Model V A) (test : I → A → Bool) (n : Nat) (v : V) :
    NoCollapse m test (n+1) v ↔ (∀ i, live m test i v = true) ∧
      ∀ a ∈ m.menu v, NoCollapse m test n (m.next v a) := by
  constructor
  · intro ok
    refine ⟨fun i => ok 0 [] (by simp [paths]) i, ?_⟩
    intro a ha t h hh i
    have mem : a :: h ∈ paths m t.succ.val v := by
      rw [Fin.val_succ, paths]
      exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨h, hh, rfl⟩⟩
    exact ok t.succ (a :: h) mem i
  · rintro ⟨now, later⟩ ⟨k,hk⟩ h hh i
    change h ∈ paths m k v at hh
    cases k with
    | zero => simp [paths] at hh; subst h; exact now i
    | succ k =>
      rw [paths] at hh
      obtain ⟨a, ha, rest⟩ := List.mem_flatMap.mp hh
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp rest
      exact later a ha ⟨k, by omega⟩ u hu i

-- Локальная симуляция. Один и тот же ответ годится для всех будущих хвостов.
structure Simulation (m : Model V A) (q : A → A) (R : V → V → Prop) : Prop where
  step : ∀ l s, R l s → ∀ a ∈ m.menu l,
    ∃ b ∈ m.menu s, q b = a ∧ R (m.next l a) (m.next s b)

theorem liftPaths {m : Model V A} {q : A → A} {R : V → V → Prop}
    (sim : Simulation m q R) (k : Nat) {l s : V} (r : R l s) :
    ∀ h ∈ paths m k l, ∃ w ∈ paths m k s, w.map q = h := by
  induction k generalizing l s with
  | zero => simp [paths]
  | succ k ih =>
    intro h hh
    rw [paths] at hh ⊢
    obtain ⟨a, ha, rest⟩ := List.mem_flatMap.mp hh
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp rest
    obtain ⟨b,hb,eq,r'⟩ := sim.step l s r a ha
    obtain ⟨w,hw,ew⟩ := ih r' u hu
    exact ⟨b :: w, List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨w,hw,rfl⟩⟩,
      by simp [eq,ew]⟩

def Split (m : Model V A) (q : A → A) (s : V) :=
  ∃ b ∈ m.menu s, ∃ c ∈ m.menu s, c ≠ b ∧ q c = q b

private theorem singlePath {m : Model V A} {v : V} {a : A} (h : a ∈ m.menu v) :
    [a] ∈ paths m 1 v := by
  rw [paths]; exact List.mem_flatMap.mpr ⟨a,h,List.mem_map.mpr ⟨[], by simp [paths],rfl⟩⟩

theorem localStrict (m : Model V A) (n : Nat) (l s : V) (q : A → A) (R : V → V → Prop)
    (sim : Simulation m q R) (r : R l s) (extra : Split m q s) :
    Strict (profile m (n+1) s) (profile m (n+1) l) := by
  apply redundantCollapse _ _ (fun _ => List.map q)
  · exact fun t => liftPaths sim t.val r
  · obtain ⟨b,hb,c,hc,ne,e⟩ := extra
    exact ⟨⟨1,by omega⟩,[b],singlePath hb,.inr ⟨[c],singlePath hc,by simp [ne], by simp [e]⟩⟩

-- Ни готовый профиль, ни произвольный safe, ни Strict не входят в предпосылку.
theorem closed (m : Model V A) (test : I → A → Bool) (n : Nat) (xs : List X) (start : X → V)
    (repair : ∀ x ∈ xs, ¬ NoCollapse m test (n+1) (start x) →
      ∃ y ∈ xs, NoCollapse m test (n+1) (start y) ∧ ∃ q R, Simulation m q R ∧
        R (start x) (start y) ∧ Split m q (start y)) :
    ∀ x, MaximalIn (· ∈ xs) (fun a b => Strict (profile m (n+1) (start a))
      (profile m (n+1) (start b))) x → NoCollapse m test (n+1) (start x) := by
  apply (allMaximalPreserveIff xs (fun x => NoCollapse m test (n+1) (start x))
    (fun x => profile m (n+1) (start x))).mpr
  intro x hx bad
  obtain ⟨y, hy, ok, q, R, sim, r, extra⟩ := repair x hx bad
  exact ⟨y,hy,ok,localStrict m n _ _ q R sim r extra⟩

-- Участники C, K, B. Первое действие C выбирает режим, затем C наблюдает.
-- 0 у K обозначает только отсутствие деятельности. В режиме потери оно поглощающее.
inductive State where | root | keep | loss
deriving DecidableEq
open State
abbrev Act := List Nat

def menus (size : Nat) : State → List (List Nat)
  | root => [[1,2],[1],[1]]
  | keep => [[1],[1,2],List.range' 1 size]
  | loss => [[1],[0],List.range' 1 size]

-- В двухканальной модели B выбирает ожидание, один из каналов или одну
-- из двух разных задач на обоих. В независимом контроле конфликтов нет.
def joint (size : Nat) (v : State) :=
  feasible (tuples (menus size v)) fun a => match a with
    | [_, k, b] => size == 5 && k != 0 && (decide (4 ≤ b) || b == k + 1)
    | _ => true

theorem slotWitness : joint 5 keep = [[1,1,1],[1,1,3],[1,2,1],[1,2,2]] ∧
    joint 5 loss = [[1,0,1],[1,0,2],[1,0,3],[1,0,4],[1,0,5]] := by decide

def nextState (v : State) (a : Act) : State :=
  if v = root then (if a.head? = some 1 then keep else loss) else v

def world (size : Nat) (ok : ∀ v, (joint size v).Nodup) : Model State Act :=
  ⟨joint size, ok, nextState, fun _ => 0⟩

def work (i : Fin 3) (a : Act) := a[i.val]?.getD 0 != 0

def five := world 5 (by intro v; cases v <;> decide)

theorem roots : [1,1,1] ∈ five.menu root ∧ [2,1,1] ∈ five.menu root ∧
    five.next root [1,1,1] = keep ∧ five.next root [2,1,1] = loss := by decide

theorem surviving (n : Nat) : NoCollapse five work n keep := by
  have now : ∀ i, live five work i keep = true := by decide
  induction n with
  | zero =>
    intro t h hh i
    have eq : t.val = 0 := by omega
    rw [eq, paths] at hh; simp at hh; subst h; exact now i
  | succ n ih => exact (localSafety _ _ _ _).mpr ⟨now, fun _ _ => ih⟩

theorem lost (n : Nat) : ¬ NoCollapse five work n loss := by
  intro h
  have impossible := h ⟨0,by omega⟩ [] (by simp [paths]) 1
  exact (by decide : live five work 1 loss ≠ true) impossible

-- На каждой положительной глубине режим потери строго выигрывает.
private theorem nextCount (v : State) (hv : v ≠ root) (k : Nat) :
    (paths five (k+1) v).length = (five.menu v).length * (paths five k v).length := by
  rw [recurrence]
  have eq (a : Act) : five.next v a = v := by change nextState v a = v; simp [nextState,hv]
  simp only [eq]
  generalize five.menu v = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem lossWins (n : Nat) : Strict (profile five (n+1) loss) (profile five (n+1) keep) := by
  have gt (k : Nat) : (paths five (k+1) keep).length < (paths five (k+1) loss).length := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [nextCount keep (by decide),nextCount loss (by decide)]
      rw [show (five.menu keep).length = 4 by decide,show (five.menu loss).length = 5 by decide]
      omega
  constructor
  · intro t
    change (paths five t.val keep).length ≤ (paths five t.val loss).length
    cases t.val with
    | zero => exact Nat.le_refl _
    | succ k => exact Nat.le_of_lt (gt k)
  · exact ⟨⟨1,by omega⟩,gt 0⟩

theorem unsafeMaximum (n : Nat) : NoCollapse five work (n+1) keep ∧
    ¬ NoCollapse five work (n+1) loss ∧ MaximalIn (· ∈ [keep,loss])
    (fun a b => Strict (profile five (n+1) a) (profile five (n+1) b)) loss := by
  refine ⟨surviving _, lost _, by simp, ?_⟩
  intro y hy h
  simp at hy
  rcases hy with rfl | rfl
  · obtain ⟨_,t,ht⟩ := lossWins n
    exact Nat.not_lt_of_ge (h.1 t) ht
  · obtain ⟨_,t,ht⟩ := h; exact Nat.lt_irrefl _ ht
-- Независимая положительная проверка: убираем только возможность выбора K,
-- а не варианты B. Оба решения по-прежнему доступны в одном корне.
def two := world 2 (by intro v; cases v <;> decide)

def forgetK : Act → Act
  | [c,_,b] => [c,0,b]
  | a => a

theorem repaired (n : Nat) :
    ∀ x, MaximalIn (· ∈ [keep,loss]) (fun a b => Strict (profile two (n+1) a)
      (profile two (n+1) b)) x → NoCollapse two work (n+1) x := by
  have ok (k : Nat) : NoCollapse two work k keep := by
    have now : ∀ i, live two work i keep = true := by decide
    induction k with
    | zero =>
      intro t h hh i
      have eq : t.val = 0 := by omega
      rw [eq, paths] at hh; simp at hh; subst h; exact now i
    | succ k ih => exact (localSafety _ _ _ _).mpr ⟨now, fun _ _ => ih⟩
  apply closed two work n [keep,loss] id
  intro x hx bad
  simp at hx
  rcases hx with rfl | rfl
  · exact (bad (ok _)).elim
  refine ⟨keep, by simp, ok _, forgetK, fun l s => l = loss ∧ s = keep, ?_, ⟨rfl,rfl⟩, ?_⟩
  · constructor
    rintro l s ⟨rfl,rfl⟩ a ha
    change a ∈ [[1,0,1],[1,0,2]] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact ⟨[1,1,1],by decide,rfl,rfl,rfl⟩
    · exact ⟨[1,1,2],by decide,rfl,rfl,rfl⟩
  · exact ⟨[1,1,1],by decide,[1,2,1],by decide,by decide,rfl⟩

-- Точное условие: y выбирается до квантора по срокам. Для каждой пары
-- допускается собственный способ сопоставить записи историй.
theorem exactCriterion [DecidableEq A] (m : Model V A) (test : I → A → Bool)
    (n : Nat) (xs : List V) (q : V → V → List A → List A) :
    let p := profile m n
    let safe := NoCollapse m test n
    let cost := fun x y (t : Fin (n+1)) => blocked (paths m t.val x) ((paths m t.val y).map (q x y))
    let gain := fun x y (t : Fin (n+1)) =>
      let u := paths m t.val x
      let w := (paths m t.val y).map (q x y)
      novel u w + gains u w
    (∀ x, MaximalIn (· ∈ xs) (fun a b => Strict (p a) (p b)) x → safe x) ↔
      (∀ x ∈ xs, ¬ safe x → ∃ y ∈ xs, safe y ∧
        (∀ t, cost x y t ≤ gain x y t) ∧ ∃ t, cost x y t < gain x y t) := by
  intro p safe cost gain
  rw [allMaximalPreserveIff xs safe p]
  constructor
  · intro h x hx bad
    obtain ⟨y,hy,ok,gt⟩ := h x hx bad
    exact ⟨y,hy,ok,(collapseDominanceIff (p y) (p x) (fun _ => q x y)).mp gt⟩
  · intro h x hx bad
    obtain ⟨y,hy,ok,gt⟩ := h x hx bad
    exact ⟨y,hy,ok,(collapseDominanceIff (p y) (p x) (fun _ => q x y)).mpr gt⟩

-- Вычислимый поиск: список кандидатов извлекается из общего корня.
-- Здесь совместный ход в корне полностью определён решением C.
def options (m : Model State Act) := (m.menu root).map (m.next root)

theorem available : options two = [keep,loss] ∧ options five = [keep,loss] := by decide

def safeB (m : Model State Act) (n : Nat) (v : State) : Bool :=
  (List.finRange (n+1)).all fun t => (paths m t.val v).all fun h =>
    (List.finRange 3).all fun i => live m work i (endAt m v h)

theorem safeB_spec (m : Model State Act) (n : Nat) (v : State) :
    safeB m n v = true ↔ NoCollapse m work n v := by
  simp [safeB, NoCollapse, List.all_eq_true]

def betterB (m : Model State Act) (n : Nat) (s l : State) : Bool :=
  let count := fun v (t : Fin (n+1)) => (paths m t.val v).length
  ((List.finRange (n+1)).all fun t => decide (count l t ≤ count s t)) &&
  ((List.finRange (n+1)).any fun t => decide (count l t < count s t))

theorem betterB_spec (m : Model State Act) (n : Nat) (s l : State) :
    betterB m n s l = true ↔ Strict (profile m n s) (profile m n l) := by
  simp [betterB, Strict, Dominates, profile, List.all_eq_true, List.any_eq_true]

def replacements (m : Model State Act) (n : Nat) (x : State) :=
  (options m).filter fun y => safeB m n y && betterB m n y x

theorem search_spec (m : Model State Act) (n : Nat) :
    (∀ x, MaximalIn (· ∈ options m) (fun a b => Strict (profile m n a) (profile m n b)) x →
      NoCollapse m work n x) ↔
    (∀ x ∈ options m, safeB m n x ≠ true → ∃ y, y ∈ replacements m n x) := by
  rw [allMaximalPreserveIff (options m) (NoCollapse m work n) (profile m n)]
  simp only [replacements, List.mem_filter, Bool.and_eq_true, safeB_spec, betterB_spec, ne_eq]

theorem runSearch : replacements two 2 loss = [keep] ∧ replacements five 2 loss = [] := by
  decide
end H15
