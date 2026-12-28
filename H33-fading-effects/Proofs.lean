import Std

namespace H33

def Tail (d : Nat → Prop) (s T : Nat) : Prop := ∀ t, s ≤ t → t ≤ T → ¬ d t

theorem later {d : Nat → Prop} {s u T : Nat} (h : Tail d s T) (le : s ≤ u) :
    Tail d u T := fun t hu ht => h t (Nat.le_trans le hu) ht

theorem last {d : Nat → Prop} {s T k : Nat} (hd : d k) (hk : k ≤ T)
    (finalDiff : ∀ t, d t → t ≤ T → t ≤ k) : Tail d s T ↔ k < s := by
  constructor
  · exact fun h => Nat.lt_of_not_ge (fun le => h k le hk hd)
  · intro h t hs ht dt
    have bound := finalDiff t dt ht
    omega

theorem balance (kept gone added : Nat) :
    kept + added < kept + gone ↔ added < gone := by omega

end H33

#print axioms H33.later
#print axioms H33.last
#print axioms H33.balance
