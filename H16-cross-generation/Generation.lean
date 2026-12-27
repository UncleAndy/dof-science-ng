import DOF
open DOF
namespace H16

-- Each list entry is a distinct (K mode, B operation); C observes.
def menu (r s : Nat) :=
  ((List.range (2+r)).map fun i => (false,i)) ++ ((List.range (2+s)).map fun i => (true,i))

theorem count (r s : Nat) : (menu r s).length = 4+r+s := by
  simp [menu]; omega

def wins (a b n : Nat) := (∀ t ≤ n, b^t ≤ a^t) ∧ ∃ t ≤ n, b^t < a^t

theorem boundary (a b n : Nat) : wins a b (n+1) ↔ b < a := by
  constructor
  · rintro ⟨_,t,_,lt⟩
    apply Nat.lt_of_not_ge
    intro h
    exact Nat.not_lt_of_ge (Nat.pow_le_pow_left h t) lt
  · intro h
    exact ⟨fun t _ => Nat.pow_le_pow_left (Nat.le_of_lt h) t, 1, by omega, by simpa⟩

theorem keepIff (r s d n : Nat) : wins (menu r s).length (3+d) (n+1) ↔ d < 1+r+s := by
  rw [count,boundary]; omega

theorem guaranteedButLoss (r s n : Nat) (h : 0 < r) (hs : r < s) :
    0 < min r s ∧ r < s ∧ wins (3+(2+r+s)) (menu r s).length (n+1) := by
  rw [count,boundary]; omega

-- Link the power comparison to the actual path recurrence for stationary states.
theorem stationary {V A : Type} (m : Model V A) (v : V) (stay : ∀ a, m.next v a = v)
    (t : Nat) : (paths m t v).length = (m.menu v).length ^ t := by
  induction t with
  | zero => simp [paths]
  | succ t ih =>
    rw [recurrence, Nat.pow_succ, Nat.mul_comm]
    simp only [stay, ih]
    generalize (m.menu v).length ^ t = z
    generalize m.menu v = l
    induction l with
    | nil => simp
    | cons a l h => simp only [List.map_cons,List.sum_cons,h,List.length_cons,Nat.succ_mul]; omega
end H16
