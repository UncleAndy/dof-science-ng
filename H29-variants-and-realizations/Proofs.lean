import Std

namespace H29

variable {A B Y D : Type}

theorem rectangle (f : A → B → Option Y) {a a' : A} {b b' : B}
    (row : ∀ z, f a z = f a' z) (col : ∀ z, f z b = f z b') : f a b = f a' b' :=
  (row b).trans (col a')

theorem necessary (f : A → B → Option Y) (q : A → D) (g : D → B → Option Y)
    (fact : ∀ a b, f a b = g (q a) b) {a a' : A} (h : q a = q a') :
    ∀ b, f a b = f a' b := by
  intro b
  rw [fact, fact, h]

theorem aliases (f : A → B → Option Y) (decode : D → B)
    (onto : ∀ b, ∃ d, decode d = b) (a a' : A) :
    (∀ d, f a (decode d) = f a' (decode d)) ↔ (∀ b, f a b = f a' b) := by
  constructor
  · intro h b
    obtain ⟨d, rfl⟩ := onto b
    exact h d
  · intro h d
    exact h (decode d)

end H29

#print axioms H29.rectangle
#print axioms H29.necessary
#print axioms H29.aliases
