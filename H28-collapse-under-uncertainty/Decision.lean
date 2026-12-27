import Std

namespace H28

variable {W O A : Type}

def Works (obs : W → O) (safe : W → A → Prop) (policy : O → A) : Prop :=
  ∀ w, safe w (policy (obs w))

theorem cells (obs : W → O) (safe : W → A → Prop) :
    (∃ policy, Works obs safe policy) ↔ ∀ o, ∃ a, ∀ w, obs w = o → safe w a := by
  constructor
  · rintro ⟨policy,h⟩ o
    refine ⟨policy o, ?_⟩
    intro w e
    rw [← e]
    exact h w
  · intro h
    exact ⟨fun o => Classical.choose (h o), fun w => Classical.choose_spec (h (obs w)) w rfl⟩

theorem obstruction (obs : W → O) (safe : W → A → Prop) (x y : W)
    (same : obs x = obs y) (disjoint : ∀ a, safe x a → ¬ safe y a) :
    ¬ ∃ policy, Works obs safe policy := by
  rintro ⟨policy,h⟩
  have hx := h x
  rw [same] at hx
  exact disjoint _ hx (h y)

theorem refineSignal {O' : Type} (obs : W → O) (fine : W → O') (forget : O' → O)
    (factors : ∀ w, forget (fine w) = obs w) (safe : W → A → Prop)
    (h : ∃ policy, Works obs safe policy) : ∃ policy, Works fine safe policy := by
  obtain ⟨policy,hp⟩ := h
  refine ⟨fun o => policy (forget o), ?_⟩
  intro w
  change safe w (policy (forget (fine w)))
  rw [factors]
  exact hp w

theorem delay (obs : W → O) (survive : W → Prop) (safe : W → A → Prop) :
    (∃ policy : O → A, ∀ w, survive w ∧ safe w (policy (obs w))) ↔
    (∀ w, survive w) ∧ (∀ o, ∃ a, ∀ w, obs w = o → safe w a) := by
  rw [← cells obs safe]
  constructor
  · rintro ⟨policy,h⟩
    exact ⟨fun w => (h w).1, policy, fun w => (h w).2⟩
  · rintro ⟨h,policy,hp⟩
    exact ⟨policy, fun w => ⟨h w, hp w⟩⟩

-- Integer probability units on a common grid. The interval is clipped at 0 and cap.
theorem robustThreshold (cap prediction error threshold : Nat) (valid : prediction ≤ cap) :
    (∀ p : Nat, p ≤ cap → prediction ≤ p + error → p ≤ prediction + error → threshold < p)
    ↔ threshold + error < prediction := by
  constructor
  · intro h
    have := h (prediction - error) (by omega) (by omega) (by omega)
    omega
  · intros
    omega

end H28

#print axioms H28.cells
#print axioms H28.obstruction
#print axioms H28.refineSignal
#print axioms H28.delay
#print axioms H28.robustThreshold
