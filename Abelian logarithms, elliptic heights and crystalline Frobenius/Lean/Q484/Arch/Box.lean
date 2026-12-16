import Mathlib

namespace Q484.Arch

variable (α : Type*) [Fintype α] (d : ℕ) {N R : ℕ}

/-- L879. A column is exceptional if any frequency coordinate lies
in the one-dimensional set adjacent to a partition face. -/
noncomputable def boxBad (s : Finset (Fin N)) : Finset (α × (Fin d → Fin N)) :=
  Finset.univ.filter fun x => ∃ i, x.2 i ∈ s

@[simp] theorem mem_boxBad {s : Finset (Fin N)} (x : α × (Fin d → Fin N)) :
    x ∈ boxBad α d s ↔ ∃ i, x.2 i ∈ s := by
  simp [boxBad]

/-- Swap the selected coordinate with a free index. The resulting
injection gives the marginal count without division by a grid size. -/
theorem box_coordinate_card (s : Finset (Fin N)) (i : Fin d)
    (hs : s.card * R ^ 40 ≤ 2 * N) :
    (Finset.univ.filter (fun x : α × (Fin d → Fin N) => x.2 i ∈ s)).card *
      R ^ 40 ≤ 2 * Fintype.card (α × (Fin d → Fin N)) := by
  classical
  let t := Finset.univ.filter (fun x : α × (Fin d → Fin N) => x.2 i ∈ s)
  change t.card * R ^ 40 ≤ _
  by_cases hN : N = 0
  · have ht : t = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x _
      have hx := (x.2 i).isLt
      omega
    simp [ht]
  let swap : (↥t × Fin N) → (↥s × (α × (Fin d → Fin N))) :=
    fun p => (⟨p.1.val.2 i, (Finset.mem_filter.mp p.1.property).2⟩,
      p.1.val.1, Function.update p.1.val.2 i p.2)
  let restore : (↥s × (α × (Fin d → Fin N))) → ((α × (Fin d → Fin N)) × Fin N) :=
    fun p => ((p.2.1, Function.update p.2.2 i p.1.val), p.2.2 i)
  have undo (p : ↥t × Fin N) : restore (swap p) = (p.1.val, p.2) := by
    simp [restore, swap]
  have hinj : Function.Injective swap := by
    intro p q hpq
    have he := congrArg restore hpq
    rw [undo, undo] at he
    have hfst := congrArg Prod.fst he
    have hsnd := congrArg Prod.snd he
    exact Prod.ext (Subtype.ext hfst) hsnd
  have hcount : t.card * N ≤ s.card * Fintype.card (α × (Fin d → Fin N)) := by
    simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using
      Fintype.card_le_of_injective swap hinj
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hN)
  calc
    _ = t.card * N * R ^ 40 := by ring
    _ ≤ s.card * Fintype.card (α × (Fin d → Fin N)) * R ^ 40 :=
      Nat.mul_le_mul_right _ hcount
    _ = s.card * R ^ 40 * Fintype.card (α × (Fin d → Fin N)) := by ring
    _ ≤ 2 * N * Fintype.card (α × (Fin d → Fin N)) := Nat.mul_le_mul_right _ hs
    _ = _ := by ring

theorem boxBad_card (s : Finset (Fin N)) (hs : s.card * R ^ 40 ≤ 2 * N) :
    (boxBad α d s).card * R ^ 40 ≤ 2 * d * Fintype.card (α × (Fin d → Fin N)) := by
  classical
  let slab := fun i : Fin d =>
    Finset.univ.filter (fun x : α × (Fin d → Fin N) => x.2 i ∈ s)
  have he : boxBad α d s = Finset.univ.biUnion slab := by
    ext x
    simp [slab]
  rw [he]
  calc
    _ ≤ (∑ i : Fin d, (slab i).card) * R ^ 40 :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ i : Fin d, (slab i).card * R ^ 40 := Finset.sum_mul _ _ _
    _ ≤ ∑ _i : Fin d, 2 * Fintype.card (α × (Fin d → Fin N)) :=
      Finset.sum_le_sum fun i _ => box_coordinate_card α d s i hs
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]; ring

end Q484.Arch
