import Std

namespace H30

variable {A B X : Type}

theorem forget (p : Nat → X → A) (cut : Nat → Nat → A → A)
    (h : ∀ s t, s ≤ t → ∀ x, cut s t (p t x) = p s x)
    {s t : Nat} (le : s ≤ t) {x y : X} (same : p t x = p t y) : p s x = p s y := by
  rw [← h s t le x, ← h s t le y, same]

theorem cover {xs ys : List A} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (sub (by simp : a ∈ a :: xs))
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have small : xs ⊆ l ++ r := by
      intro b hb
      have ne : b ≠ a := by intro e; exact fresh (e ▸ hb)
      have h := sub (List.mem_cons_of_mem a hb)
      simpa [ne] using h
    have bound := ih rest small
    simp only [List.length_append, List.length_cons] at *
    omega

theorem refine (joint : X → Prop) (fine : X → B) (coarse : X → A) (cut : B → A)
    (h : ∀ x, joint x → cut (fine x) = coarse x)
    (early : List A) (late : List B) (nd : early.Nodup)
    (source : ∀ a ∈ early, ∃ x, joint x ∧ coarse x = a)
    (target : ∀ x, joint x → fine x ∈ late) : early.length ≤ late.length := by
  have incl : early ⊆ late.map cut := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := source a ha
    exact List.mem_map.mpr ⟨fine x, target x hx, h x hx⟩
  simpa using cover nd incl

theorem gains (extras : List Nat) :
    (extras.map (fun n => n + 1)).sum = extras.length + extras.sum := by
  induction extras with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

end H30

#print axioms H30.forget
#print axioms H30.cover
#print axioms H30.refine
#print axioms H30.gains
