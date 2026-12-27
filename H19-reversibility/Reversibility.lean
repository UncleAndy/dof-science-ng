import DOF
open DOF
namespace H19

set_option maxRecDepth 200000

-- Pure filter removal (§1 of the report): removing a filter appends extra
-- actions to a menu; transitions agree on the original actions.
structure Filter (V A : Type) where
  res : Model V A
  free : Model V A
  extra : V → List A
  menu_eq : ∀ v, free.menu v = res.menu v ++ extra v
  same_next : ∀ v a, a ∈ res.menu v → res.next v a = free.next v a

-- flatMap is monotone pointwise over the same list.
theorem flatMap_mono {α β : Type} (f g : α → List β) :
    ∀ (l : List α), (∀ a, a ∈ l → List.Sublist (f a) (g a)) →
      List.Sublist (l.flatMap f) (l.flatMap g) := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
      intro hpt
      have h1 : List.Sublist (l.flatMap f) (l.flatMap g) :=
        ih (fun b hb => hpt b (by simp [hb]))
      have h2 : List.Sublist (f a) (g a) := hpt a (by simp)
      simp only [List.flatMap_cons]
      exact List.Sublist.append h2 h1

-- The inclusion (H19 induction): every restricted history is a free history.
theorem pathsSublist (F : Filter V A) :
    ∀ t v, List.Sublist (paths F.res t v) (paths F.free t v) := by
  intro t
  induction t with
  | zero => intro v; exact List.Sublist.refl (paths F.res 0 v)
  | succ t ih =>
      intro v
      show List.Sublist
        ((F.res.menu v).flatMap fun a => (paths F.res t (F.res.next v a)).map (a :: ·))
        ((F.free.menu v).flatMap fun a => (paths F.free t (F.free.next v a)).map (a :: ·))
      have hmono : List.Sublist
          ((F.res.menu v).flatMap fun a => (paths F.res t (F.res.next v a)).map (a :: ·))
          ((F.res.menu v).flatMap fun a => (paths F.free t (F.free.next v a)).map (a :: ·)) := by
        apply flatMap_mono
        intro a ha
        have sn : F.res.next v a = F.free.next v a := F.same_next v a ha
        rw [sn]
        exact List.Sublist.map (a :: ·) (ih (F.free.next v a))
      have hprefix : List.Sublist
          ((F.res.menu v).flatMap fun a => (paths F.free t (F.free.next v a)).map (a :: ·))
          ((F.free.menu v).flatMap fun a => (paths F.free t (F.free.next v a)).map (a :: ·)) := by
        rw [F.menu_eq v, List.flatMap_append]
        exact List.sublist_append_left _ _
      exact List.Sublist.trans hmono hprefix

theorem filterInclusion (F : Filter V A) (t : Nat) (v : V) :
    (paths F.res t v).length ≤ (paths F.free t v).length :=
  List.Sublist.length_le (pathsSublist F t v)

-- An added root action with a suffix of length t contributes a new path.
theorem filterStrict (F : Filter V A) (t : Nat) (v : V) (a : A)
    (ha : a ∈ F.extra v) (h : paths F.free t (F.free.next v a) ≠ []) :
    (paths F.res (t+1) v).length < (paths F.free (t+1) v).length := by
  let f := fun b => (paths F.free t (F.free.next v b)).map (b :: ·)
  have sub : List.Sublist (paths F.res (t+1) v) ((F.res.menu v).flatMap f) := by
    simp only [paths]
    apply flatMap_mono
    intro b hb
    rw [F.same_next v b hb]
    exact List.Sublist.map (b :: ·) (pathsSublist F t (F.free.next v b))
  have ex : ∃ l, l ∈ paths F.free t (F.free.next v a) := by
    cases he : paths F.free t (F.free.next v a) with
    | nil => exact False.elim (h he)
    | cons x xs => exact ⟨x, by simp⟩
  obtain ⟨l, hl⟩ := ex
  have mem : a :: l ∈ (F.extra v).flatMap f :=
    List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨l, hl, rfl⟩⟩
  have pos := List.length_pos_of_mem mem
  apply Nat.lt_of_le_of_lt sub.length_le
  change _ < ((F.free.menu v).flatMap f).length
  rw [F.menu_eq v, List.flatMap_append, List.length_append]
  exact Nat.lt_add_of_pos_right pos

-- Concrete witness: at a cleared node, hold keeps A at 8 joint actions and
-- release restores the full 12 (A=risk × B × C); both steps cleared give
-- 64 vs 144 histories, and strictness is decidable for any fixed horizon.
private def holdModel : Model Nat Nat where
  menu _ := List.range 8
  unique _ := by decide
  next _ a := a
  time _ := 0

private def releaseModel : Model Nat Nat where
  menu _ := List.range 12
  unique _ := by decide
  next _ a := a
  time _ := 0

private def clearedFilter : Filter Nat Nat where
  res := holdModel
  free := releaseModel
  extra _ := [8,9,10,11]
  menu_eq := by intro v; show List.range 12 = List.range 8 ++ [8,9,10,11]; decide
  same_next := by intro v a ha; rfl

theorem clearedNodeInclusion (t : Nat) :
    (paths holdModel t 0).length ≤ (paths releaseModel t 0).length :=
  filterInclusion clearedFilter t 0

theorem clearedNodeStrict :
    (paths holdModel 2 0).length < (paths releaseModel 2 0).length := by
  decide

theorem clearedNodeWitness :
    (paths holdModel 2 0).length = 64 ∧ (paths releaseModel 2 0).length = 144 ∧
    (paths holdModel 3 0).length = 512 ∧ (paths releaseModel 3 0).length = 1728 := by
  decide

end H19
