import SymAverageSpectralCompact
import SymAverageSpectralLimit
import SymAverageSpectralCommute
import SymAverageSpectralBessel
import SymAverageSpectralEigen
import SymAverageSpectralSqrt
open Filter Topology ComplexConjugate
open scoped InnerProductSpace
namespace Sym.Average
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem weak_average (U : H ≃ₗᵢ[ℂ] H) (x : H) (f : Ultrafilter ℕ) :
    ∃ A : H →L[ℂ] H, ∀ z y : H, Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range n, ⟪z,(U^j) x⟫_ℂ * ⟪(U^j) x,y⟫_ℂ) / n)
      (f : Filter ℕ) (𝓝 ⟪A z,y⟫_ℂ) := by
  let T := fun n : ℕ => (n : ℂ)⁻¹ • ∑ j ∈ Finset.range n,
    (innerSL ℂ ((U^j) x)).smulRight ((U^j) x)
  have bound : ∀ n, ‖T n‖ ≤ ‖x‖ ^ 2 := by
    intro n
    by_cases h : n = 0
    · simp [T,h]
    have hn : 0 < (n : ℝ) := by positivity
    unfold T
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ Finset.range n, ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => by
          simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul]
          apply (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)).trans
          simp only [LinearIsometryEquiv.norm_map]
          exact le_of_eq (by ring)
      _ = _ := by simp
  obtain ⟨A,h⟩ := weak_operator_limit T f _ bound
  refine ⟨A,fun z y => ?_⟩
  simpa [T,sum_apply,inner_smul_left,sum_inner,div_eq_inv_mul,mul_comm] using h z y
theorem spectral (U : H ≃ₗᵢ[ℂ] H) (x y : H)
    (orth : ∀ v : H, ∀ c : ℂ, U v = c • v → ⟪x, v⟫_ℂ = 0) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, ‖⟪(U ^ j) x, y⟫_ℂ‖) / n) atTop (𝓝 0) := by
  apply abs_of_squares (fun j => ⟪(U ^ j) x, y⟫_ℂ)
  rw [tendsto_iff_ultrafilter]
  intro f hf
  obtain ⟨A,hA⟩ := weak_average U x f
  have hc := compact_of_bessel A _ (weak_bessel U x A _ hA)
  have comm := weak_commute U x A _ hf hA
  have hs : A.IsSymmetric := by
    intro z w
    have l := (Complex.continuous_conj.tendsto _).comp (hA w z)
    rw [inner_conj_symm] at l
    apply tendsto_nhds_unique (hA z w)
    simpa [Function.comp_def,map_sum,inner_conj_symm,mul_comm] using l
  have ha : A = 0 := by
    apply compact_eq_zero U A hc hs comm
    intro z v c e
    have p : ∀ j : ℕ, ⟪(U ^ j) x, v⟫_ℂ = 0 := by
      intro j
      induction j with
      | zero => simpa using orth v c e
      | succ j ih =>
        by_cases h : c = 0
        · have hv : v = 0 := U.injective (by simp [e,h])
          simp [hv]
        rw [pow_succ']
        apply (mul_eq_zero.mp (show c * ⟪U ((U ^ j) x),v⟫_ℂ = 0 from by
          rw [← inner_smul_right,← e,U.inner_map_map,ih])).resolve_left h
    simpa [p] using (tendsto_nhds_unique (hA z v)
      (show Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, ⟪z,(U^j) x⟫_ℂ * ⟪(U^j) x,v⟫_ℂ) / n)
        (f : Filter ℕ) (𝓝 0) from by simpa [p] using (tendsto_const_nhds (x := (0 : ℂ)) (f := (f : Filter ℕ)))))
  simpa [ha,inner_conj_symm] using hA y y
#print axioms spectral
end Sym.Average
