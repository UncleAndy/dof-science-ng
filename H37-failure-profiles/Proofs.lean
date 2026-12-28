import Std
namespace H37

def a : Fin 8 → Nat := fun i => [15,6,10,0,12,0,0,0][i.val]!
def b : Fin 8 → Nat := fun i => [15,9,10,0,12,0,0,0][i.val]!
def size (n : Nat) := n % 2 + n / 2 % 2 + n / 4 % 2 + n / 8 % 2

theorem pairwise : ∀ i j, size (a i &&& a j) = size (b i &&& b j) := by decide +kernel

theorem gap : (a 0 &&& a 1 &&& a 2 &&& a 4) = 0 ∧
    (b 0 &&& b 1 &&& b 2 &&& b 4) = 8 := by decide

theorem fixed {R X : Type} (needs : R → X → Prop)
    (family : (X → Prop) → Prop) (r : R) :
    (∀ w, family w → ∀ x, needs r x → ¬ w x) ↔
    (∀ x, needs r x → ¬ ∃ w, family w ∧ w x) := by
  constructor
  · rintro h x hx ⟨w, hw, hit⟩
    exact h w hw x hx hit
  · exact fun h w hw x hx hit => h x hx ⟨w, hw, hit⟩
end H37
#print axioms H37.pairwise
#print axioms H37.gap
#print axioms H37.fixed
