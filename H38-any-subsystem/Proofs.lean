import Std
namespace H38

abbrev Weak {I : Type} (a b : I → Nat) : Prop := ∀ i, b i ≤ a i
abbrev Better {I : Type} (a b : I → Nat) : Prop :=
  Weak a b ∧ ∃ i, b i < a i

theorem strictTrans {I : Type} {a b c : I → Nat}
    (ab : Better a b) (bc : Better b c) : Better a c := by
  obtain ⟨hab, i, hi⟩ := ab
  exact ⟨fun j => Nat.le_trans (bc.1 j) (hab j), i, Nat.lt_of_le_of_lt (bc.1 i) hi⟩

theorem noReverse {I J : Type} (a b : I → Nat) (f : J → I)
    (h : Weak a b) : ¬ Better (b ∘ f) (a ∘ f) := by
  rintro ⟨_, j, hj⟩
  exact (Nat.not_lt_of_le (h (f j))) hj

theorem veto {I : Type} (a b : I → Nat) (i : I) (h : a i < b i) : ¬ Weak a b := by
  intro h'
  exact Nat.not_le_of_lt h (h' i)

theorem commonBest {I D : Type} (p : D → I → Nat) (d : D) :
    (∀ e, Weak (p d) (p e)) ↔ (∀ i e, p e i ≤ p d i) := by
  exact ⟨fun h i e => h e i, fun h e i => h i e⟩

theorem maximalLoss {I D : Type} (p : D → I → Nat) (lost : D → Prop) :
    (∀ l, (¬ ∃ d, Better (p d) (p l)) → ¬ lost l) ↔
    (∀ l, lost l → ∃ d, Better (p d) (p l)) := by
  constructor
  · intro h l hl
    exact Classical.byContradiction (fun hnone => h l hnone hl)
  · exact fun h l hnone hl => hnone (h l hl)

def image {X Y : Type} (p : X → Y) (a : X → Prop) (y : Y) :=
  ∃ x, a x ∧ p x = y

theorem projection {X Y : Type} (p : X → Y) (a b : X → Prop)
    (inc : ∀ x, b x → a x) : ∀ y, image p b y → image p a y := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,inc x hx,rfl⟩

-- An outside element has a default action and a second action enabled by test.
def outside {X : Type} (a test : X → Prop) := ∃ x, a x ∧ test x

theorem allContexts {X : Type} (a b : X → Prop) :
    (∀ test, outside b test → outside a test) ↔ (∀ x, b x → a x) := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,he⟩ := h (fun z => z = x) ⟨x,hx,rfl⟩
    exact he ▸ hy
  · rintro h _ ⟨x,hx,hf⟩
    exact ⟨x,h x hx,hf⟩

theorem independent {I : Type} (a b scale : I → Nat) (pos : ∀ i, 0 < scale i) :
    Weak (fun i => a i * scale i) (fun i => b i * scale i) ↔ Weak a b := by
  constructor
  · intro h i
    exact Nat.le_of_mul_le_mul_right (h i) (pos i)
  · exact fun h i => Nat.mul_le_mul_right (scale i) (h i)

-- z is the number of unrestricted internal patterns, m the outer factor.
theorem properSuperset (z m : Nat) (hm : 2 ≤ m) :
    z * m + 2 ≤ (z+1) * m := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem erasedBeats (u p q r s : Nat) (e : u ≤ p) (x : u*q ≤ p) (y : r < s) :
    u ≤ p ∧ u*q ≤ p ∧ r < s ∧ u*q*r ≤ p*s := by
  exact ⟨e,x,y,Nat.mul_le_mul x (Nat.le_of_lt y)⟩

theorem liveVeto (k : Nat) (hk : 0 < k) (x y : Nat) :
    ¬ Weak (fun i : Bool => if i then 0 else x) (fun i => if i then k else y) := by
  intro h
  have bad : k ≤ 0 := h true
  omega

end H38
#print axioms H38.strictTrans
#print axioms H38.noReverse
#print axioms H38.veto
#print axioms H38.commonBest
#print axioms H38.maximalLoss
#print axioms H38.projection
#print axioms H38.allContexts
#print axioms H38.independent
#print axioms H38.properSuperset
#print axioms H38.erasedBeats
#print axioms H38.liveVeto
