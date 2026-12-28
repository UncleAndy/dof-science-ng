import Std

namespace H35

variable {W R : Type}

def Open (ok : R → W → Prop) (routes : R → Prop) (w : W) : Prop :=
  ∃ r, routes r ∧ ok r w

theorem rescue (ok : R → W → Prop) (routes : R → Prop) (q : R) (w : W) :
    (Open ok (fun r => routes r ∨ r = q) w ∧ ¬ Open ok routes w) ↔
    (ok q w ∧ ¬ Open ok routes w) := by
  constructor
  · rintro ⟨⟨r, hr | rfl, good⟩, bad⟩
    · exact False.elim (bad ⟨r, hr, good⟩)
    · exact ⟨good, bad⟩
  · rintro ⟨good, bad⟩
    exact ⟨⟨q, Or.inr rfl, good⟩, bad⟩

theorem benefit (cells : List (Nat × Nat)) :
    (cells.map (fun p => max p.1 p.2)).sum =
    (cells.map Prod.fst).sum + (cells.map (fun p => p.2 - p.1)).sum := by
  induction cells with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem strictCell (old new : Nat) : max old new > old ↔ new > old := by omega

end H35

#print axioms H35.rescue
#print axioms H35.benefit
#print axioms H35.strictCell
