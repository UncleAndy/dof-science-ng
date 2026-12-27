import DOF

namespace H25
variable {A V W : Type}

-- The common enumeration lists each labelled tuple once.
def count (u : List A) (f : A → Bool) := (u.filter f).length

def ok (p c : A → Bool) (j : A) := p j && !c j

def entered (p c q : A → Bool) (j : A) := ok p c j && !q j

def freed (p c q d : A → Bool) (j : A) := ok p c j && q j && d j

theorem gains (u : List A) (p c q d : A → Bool) :
    count u (fun j => ok p c j && !ok q d j) =
    count u (entered p c q) + count u (freed p c q d) := by
  unfold count entered freed ok
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp at ih
    cases hp : p a <;> cases hc : c a <;> cases hq : q a <;> cases hd : d a <;>
      simp [hp, hc, hq, hd] <;> omega

theorem balance (u : List A) (f g : A → Bool) :
    count u f + count u (fun j => g j && !f j) =
    count u g + count u (fun j => f j && !g j) := by
  unfold count
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases hf : f a <;> cases hg : g a <;> simp [hf, hg] <;> omega

-- First missing edge in the reference model, indexed from zero.
def firstMiss [DecidableEq A] (m : DOF.Model V A) (v : V) : List A → Option Nat
  | [] => none
  | a :: as => if a ∈ m.menu v then (firstMiss m (m.next v a) as).map Nat.succ else some 0

theorem noMiss [DecidableEq A] (m : DOF.Model V A) (v : V) (w : List A) :
    firstMiss m v w = none ↔ w ∈ DOF.paths m w.length v := by
  induction w generalizing v with
  | nil => simp [firstMiss, DOF.paths]
  | cons a w ih =>
    by_cases ha : a ∈ m.menu v
    · simp [firstMiss, ha, DOF.paths, ih, List.mem_flatMap]
    · simp [firstMiss, ha, DOF.paths, List.mem_flatMap]

theorem pathLength (m : DOF.Model V A) (v : V) (n : Nat) (w : List A)
    (hw : w ∈ DOF.paths m n v) : w.length = n := by
  induction n generalizing v w with
  | zero => simp [DOF.paths] at hw; simp [hw]
  | succ n ih =>
    simp only [DOF.paths, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨a, _, tail, ht, rfl⟩ := hw
    exact congrArg Nat.succ (ih _ _ ht)

theorem newPath [DecidableEq A] (m : DOF.Model V A) (r : DOF.Model W A)
    (v : V) (u : W) (n : Nat) (w : List A) (hw : w ∈ DOF.paths m n v) :
    w ∉ DOF.paths r n u ↔ ∃ t, firstMiss r u w = some t ∧ ∀ s, firstMiss r u w = some s → s = t := by
  have eq := noMiss r u w
  rw [pathLength m v n w hw] at eq
  rw [← eq]
  cases h : firstMiss r u w with
  | none => simp
  | some t =>
    constructor
    · intro _; exact ⟨t, rfl, fun _ h' => (Option.some.inj h').symm⟩
    · intro _; simp

-- Recursive accounting: count all suffixes only at the first missing edge.
def extra [DecidableEq A] (m : DOF.Model V A) (r : DOF.Model W A) : Nat → V → W → Nat
  | 0, _, _ => 0
  | n+1, v, u => ((m.menu v).map fun a =>
      if a ∈ r.menu u then extra m r n (m.next v a) (r.next u a)
      else (DOF.paths m n (m.next v a)).length).sum

theorem firstSum [DecidableEq A] (m : DOF.Model V A) (r : DOF.Model W A)
    (n : Nat) (v : V) (u : W) :
    extra m r n v u = ((DOF.paths m n v).filter fun w => (firstMiss r u w).isSome).length := by
  induction n generalizing v u with
  | zero => simp [extra, DOF.paths, firstMiss]
  | succ n ih =>
    rw [extra, DOF.paths]
    generalize m.menu v = l
    induction l with
    | nil => rfl
    | cons a l hl =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.filter_append,
        List.length_append, hl]
      by_cases ha : a ∈ r.menu u
      · simp [List.filter_map, Function.comp_def, firstMiss, ha, ih]
      · have allTrue (xs : List (List A)) : xs.filter (fun _ => true) = xs := by
          induction xs with
          | nil => rfl
          | cons a xs h => simp [h]
        simp [List.filter_map, Function.comp_def, firstMiss, ha, allTrue]
theorem extraExact [DecidableEq A] (m : DOF.Model V A) (r : DOF.Model W A)
    (n : Nat) (v : V) (u : W) :
    extra m r n v u = ((DOF.paths m n v).filter fun w => decide (w ∉ DOF.paths r n u)).length := by
  rw [firstSum]
  apply congrArg List.length
  apply List.filter_congr
  intro w hw
  have h := noMiss r u w
  rw [pathLength m v n w hw] at h
  cases he : firstMiss r u w with
  | none => simp [h.mp he]
  | some t =>
    have hn : w ∉ DOF.paths r n u := fun hem => by
      have hh := h.mpr hem
      rw [he] at hh
      contradiction
    simp [hn]

end H25
