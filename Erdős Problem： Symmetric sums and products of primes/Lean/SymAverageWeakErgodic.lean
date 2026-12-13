import Mathlib
open Filter Topology
namespace Sym.Average
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem mean_square (U : H ≃ₗᵢ[ℂ] H) (w : H) :
    ∃ y : H, U (U y) = y ∧ ‖y‖ ≤ ‖w‖ ∧ ∀ x : H,
      Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, inner ℂ x ((U ^ (2*n)) w))
        atTop (𝓝 (inner ℂ x y)) := by
  let f : H →L[ℂ] H := (U.trans U).toContinuousLinearEquiv.toContinuousLinearMap
  have hf : ‖f‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖U (U z)‖ ≤ _
    simp
  let K := f.eqLocus (1 : H →L[ℂ] H)
  let y := K.orthogonalProjectionOnto w
  refine ⟨y,y.property,K.norm_orthogonalProjectionOnto_apply_le w,?_⟩
  have hpow : ∀ n : ℕ, f^[n] w = (U ^ (2*n)) w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Nat.mul_succ, pow_succ', pow_succ']
      rfl
  intro x
  have h := (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ)
    (f.tendsto_birkhoffAverage_orthogonalProjection hf w)
  simpa only [birkhoffAverage, birkhoffSum, id_eq, inner_smul_right, inner_sum, hpow] using h
#print axioms mean_square
end Sym.Average
