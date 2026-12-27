import Std

namespace H32

variable {A B C : Type}

theorem roundTrip (enc : A → B) (dec : B → A) (back : ∀ a, dec (enc a) = a)
    (xs : List A) : (xs.map enc).map dec = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [back, ih]

theorem faithful (enc : A → B) (dec : B → A) (back : ∀ a, dec (enc a) = a)
    {x y : A} (eq : enc x = enc y) : x = y := by
  rw [← back x, ← back y, eq]

theorem projected (raw : B → Prop) (old : A → Prop) (dec : B → A)
    (exactImage : ∀ a, old a ↔ ∃ b, raw b ∧ dec b = a) (proj : A → C) (c : C) :
    (∃ a, old a ∧ proj a = c) ↔ (∃ b, raw b ∧ proj (dec b) = c) := by
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, hb, rfl⟩ := (exactImage a).mp ha
    exact ⟨b, hb, h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨dec b, (exactImage _).mpr ⟨b, hb, rfl⟩, h⟩

end H32

#print axioms H32.roundTrip
#print axioms H32.faithful
#print axioms H32.projected
