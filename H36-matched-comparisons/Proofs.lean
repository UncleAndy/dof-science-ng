import Std

namespace H36

theorem matched (x y b : Int) : (x-b)-(y-b) = x-y := by omega

theorem advantage (x y b : Int) : x-b > y-b ↔ x > y := by omega

theorem profile {D : Type} (a b base : D → Int) :
    ((∀ t, a t - base t ≥ b t - base t) ∧ (∃ t, a t - base t > b t - base t)) ↔
    ((∀ t, a t ≥ b t) ∧ (∃ t, a t > b t)) := by
  constructor <;> rintro ⟨weak, t, strict⟩ <;> constructor
  · intro u; specialize weak u; omega
  · exact ⟨t, by omega⟩
  · intro u; specialize weak u; omega
  · exact ⟨t, by omega⟩

end H36

#print axioms H36.matched
#print axioms H36.advantage
#print axioms H36.profile
