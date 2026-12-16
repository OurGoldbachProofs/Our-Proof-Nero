import Q484.Spectral.FluxIntegral

open MeasureTheory

namespace Q484.Spectral

theorem integrated_sweep_flux {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {I : Type*} [Fintype I] {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : Fin r → V) (origin : V) (R : ℕ) (hR : 0 < R)
    (sites : I → Finset (Fin r)) (hne : ∀ e, (sites e).Nonempty) (bits : I → ℝ)
    (a : D → D) (ha : MeasurePreserving a μ μ)
    (g : D → V →ₗ[ℝ] ℝ) (hanti : ∀ d v, g (a d) v = -g d v)
    (hg : ∀ v, Integrable (fun d => g d v) μ)
    (hs : ∀ e, Integrable (fun d => (sites e).sup' (hne e) (fun j => g d (x j))) μ)
    (i : I → D → Fin r) (hi : ∀ e d, i e d ∈ sites e)
    (hmax : ∀ e d, ∀ j ∈ sites e, g d (x j) ≤ g d (x (i e d))) :
    (∫ d, ∑ _k : Fin (R ^ 3), ∑ e, ∑ j ∈ (sites e).erase (i e d),
      ∑ y ∈ freeChecks R (sites e) j, g d (latticePoint x origin y) / R * bits e ∂μ) =
    (R : ℝ) ^ (r + 2) *
      ∑ e, bits e * ∫ d, (sites e).sup' (hne e) (fun j => g d (x j)) ∂μ := by
  have hf (e : I) (_ : e ∈ Finset.univ) : Integrable (fun d =>
      ∑ j ∈ (sites e).erase (i e d), ∑ y ∈ freeChecks R (sites e) j,
        g d (latticePoint x origin y) / R * bits e) μ := by
    refine (Integrable.add (((hg (inputRemainder x origin R (sites e))).div_const
      (R : ℝ)).mul_const (bits e)) ((hs e).const_mul ((R : ℝ)^r / R * bits e))).congr ?_
    exact Filter.Eventually.of_forall fun d =>
      (free_flux_max x origin R (sites e) (i e d) (hi e d) (g d) (hmax e d) (bits e)).symm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow]
  rw [integral_const_mul, integral_finsetSum _ hf, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integrated_free_flux x origin R (sites e) (hne e) (bits e) a ha g hanti hg
    (hs e) (i e) (hi e) (hmax e), pow_add]
  have hr : (R : ℝ) ≠ 0 := by positivity
  field_simp <;> ring

end Q484.Spectral
