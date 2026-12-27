import Std

namespace H31

variable {M W : Type}

theorem confirmed (p q : M → Prop) (has : M → W → Prop)
    (sub : ∀ m, q m → p m) (w : W) (all : ∀ m, p m → has m w) :
    ∀ m, q m → has m w := fun m h => all m (sub m h)

theorem possible (p q : M → Prop) (has : M → W → Prop)
    (sub : ∀ m, q m → p m) (w : W) (h : ∃ m, q m ∧ has m w) :
    ∃ m, p m ∧ has m w := by
  obtain ⟨m, hq, hw⟩ := h
  exact ⟨m, sub m hq, hw⟩

theorem bounds (p q : M → Prop) (n : M → Nat) (sub : ∀ m, q m → p m)
    {l u : Nat} (outer : ∀ m, p m → l ≤ n m ∧ n m ≤ u)
    {a b : M} (ha : q a) (hb : q b) : l ≤ n a ∧ n b ≤ u :=
  ⟨(outer a (sub a ha)).1, (outer b (sub b hb)).2⟩

end H31

#print axioms H31.confirmed
#print axioms H31.possible
#print axioms H31.bounds
