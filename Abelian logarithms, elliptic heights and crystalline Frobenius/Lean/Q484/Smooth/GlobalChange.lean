import Q484.Smooth.GlobalRelabel
import Q484.Compression.PhaseSub

namespace Q484.Smooth
open Q484.Compression MvPolynomial Matrix
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {d : ℕ} (M : α × β → Matrix (Fin d) (Fin d) ℂ)

def globalChange : Matrix ↥(allSelections α (β × Fin d)) ↥(allSelections α (β × Fin d)) ℂ :=
  Matrix.of fun b c => ∑ v : ↥c.val → Fin d, if coordinateSelection c v = b then
    ∏ i : ↥c.val, M (i.val.1, i.val.2.1) i.val.2.2 (v i) else 0

set_option maxHeartbeats 1600000 in
theorem globalChange_column (r : α × β → Fin d → ℂ)
    (c : ↥(allSelections α (β × Fin d))) :
    (∏ i ∈ c.val, (M (i.1,i.2.1) *ᵥ r (i.1,i.2.1)) i.2.2) =
      ∑ b : ↥(allSelections α (β × Fin d)),
        (∏ i ∈ b.val, r (i.1,i.2.1) i.2.2) * globalChange M b c := by
  simp only [globalChange, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.prod_attach c.val (fun i =>
    (M (i.1,i.2.1) *ᵥ r (i.1,i.2.1)) i.2.2)]
  change (∏ i : ↥c.val, ∑ j : Fin d,
    M (i.val.1,i.val.2.1) i.val.2.2 j * r (i.val.1,i.val.2.1) j) = _
  rw [Fintype.prod_sum (fun (i : ↥c.val) (j : Fin d) =>
    M (i.val.1,i.val.2.1) i.val.2.2 j * r (i.val.1,i.val.2.1) j)]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold coordinateSelection
  rw [Finset.prod_map, Finset.prod_mul_distrib, mul_comm]
  rfl

theorem phase_globalChange {τ : Type*} [Fintype τ]
    (E : Matrix ↥(allSelections α (β × Fin d)) τ ℂ) (r : α × β → Fin d → ℂ) :
    phase (allSelections α (β × Fin d)) (rowForm E)
        (fun i => (M (i.1,i.2.1) *ᵥ r (i.1,i.2.1)) i.2.2) =
      phase (allSelections α (β × Fin d)) (rowForm (globalChange M * E))
        (fun i => r (i.1,i.2.1) i.2.2) := by
  simp only [phase, globalChange_column M r, rowForm_mul, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end
end Q484.Smooth
