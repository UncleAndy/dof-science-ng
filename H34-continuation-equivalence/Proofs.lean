import Std

namespace H34

variable {S A Y : Type}

def run (f : S → A → S) (x : S) : List A → S
  | [] => x
  | a :: w => run f (f x a) w

def Same (f : S → A → S) (out : S → Y) (x y : S) : Prop :=
  ∀ w, out (run f x w) = out (run f y w)

theorem unfoldSame (f : S → A → S) (out : S → Y) (x y : S) :
    Same f out x y ↔ out x = out y ∧ ∀ a, Same f out (f x a) (f y a) := by
  constructor
  · intro h
    exact ⟨h [], fun a w => h (a :: w)⟩
  · rintro ⟨h, tail⟩ w
    cases w with
    | nil => exact h
    | cons a w => exact tail a w

theorem stable (f : S → A → S) (out : S → Y) (R : S → S → Prop)
    (label : ∀ x y, R x y → out x = out y)
    (step : ∀ x y, R x y → ∀ a, R (f x a) (f y a))
    (x y : S) (h : R x y) : Same f out x y := by
  intro w
  induction w generalizing x y with
  | nil => exact label x y h
  | cons a w ih => exact ih (f x a) (f y a) (step x y h a)

end H34

#print axioms H34.unfoldSame
#print axioms H34.stable
