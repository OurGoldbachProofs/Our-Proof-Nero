import Q484.Spectral.SweepFlux
import Q484.Spectral.SweepMesh
import Q484.Spectral.SweepBoundary

namespace Q484.Spectral
open MeasureTheory Finset

theorem latticeSnapFlux {D : Type*} [MeasurableSpace D] {μ : Measure D}
    [IsFiniteMeasure μ] {I : Type*} [Fintype I] {r : ℕ}
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (R : ℕ) (hR : 0 < R)
    (sites : I → Finset (Fin r)) (hne : ∀ e, (sites e).Nonempty)
    (bits : I → ℝ) (hb : ∀ e, 0 ≤ bits e)
    (a : D → D) (ha : MeasurePreserving a μ μ)
    (g : D → (ℝ × ℝ) →ₗ[ℝ] ℝ) (hanti : ∀ d v, g (a d) v = -g d v)
    (hg : ∀ v, Integrable (fun d => g d v) μ)
    (hs : ∀ e, Integrable (fun d => (sites e).sup' (hne e) (fun j => g d (x j))) μ)
    (i : I → D → Fin r) (hi : ∀ e d, i e d ∈ sites e)
    (hmax : ∀ e d, ∀ j ∈ sites e, g d (x j) ≤ g d (x (i e d)))
    (δ : ℝ) (hδ : 0 < δ)
    (hproj : ∀ d p q, g d p - g d q ≤ cartesianLength p q)
    (hint : Integrable (fun d => ∑ _k : Fin (R^3), ∑ e, ∑ j ∈ (sites e).erase (i e d),
      ∑ y ∈ freeChecks R (sites e) j,
        g d (sweepSnap δ ((R:ℝ)⁻¹ • latticePoint x origin y)) * bits e) μ) :
    (R:ℝ)^(r+2) * ((∑ e, bits e * ∫ d, (sites e).sup' (hne e) (fun j => g d (x j)) ∂μ) -
      μ.real Set.univ * 2 * δ * ∑ e, ((sites e).card : ℝ) * r * bits e) ≤
    ∫ d, ∑ _k : Fin (R^3), ∑ e, ∑ j ∈ (sites e).erase (i e d),
      ∑ y ∈ freeChecks R (sites e) j,
        g d (sweepSnap δ ((R:ℝ)⁻¹ • latticePoint x origin y)) * bits e ∂μ := by
  let B := (∑ e, ((sites e).card : ℝ) * r * bits e) * (R:ℝ)^(r+2)
  have hf (e : I) (_ : e ∈ univ) : Integrable (fun d =>
      ∑ j ∈ (sites e).erase (i e d), ∑ y ∈ freeChecks R (sites e) j,
        g d (latticePoint x origin y) / R * bits e) μ := by
    refine (Integrable.add (((hg (inputRemainder x origin R (sites e))).div_const
      (R : ℝ)).mul_const (bits e)) ((hs e).const_mul ((R : ℝ)^r / R * bits e))).congr ?_
    exact Filter.Eventually.of_forall fun d =>
      (free_flux_max x origin R (sites e) (i e d) (hi e d) (g d) (hmax e d) (bits e)).symm
  have hex : Integrable (fun d => ∑ _k : Fin (R^3), ∑ e, ∑ j ∈ (sites e).erase (i e d),
      ∑ y ∈ freeChecks R (sites e) j, g d (latticePoint x origin y) / R * bits e) μ :=
    integrable_finsetSum _ fun _ _ => integrable_finsetSum _ hf
  have h := integral_mono (hex.sub hint) (integrable_const (μ := μ) (2*δ*B))
  have hp : ∀ d, (∑ _k : Fin (R^3), ∑ e, ∑ j ∈ (sites e).erase (i e d),
      ∑ y ∈ freeChecks R (sites e) j, g d (latticePoint x origin y) / R * bits e) -
      (∑ _k : Fin (R^3), ∑ e, ∑ j ∈ (sites e).erase (i e d),
      ∑ y ∈ freeChecks R (sites e) j,
        g d (sweepSnap δ ((R:ℝ)⁻¹ • latticePoint x origin y)) * bits e) ≤ 2*δ*B := by
    intro d
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sweepCapacity_bound R sites bits hb (fun e => i e d)) (by positivity : 0 ≤ 2*δ))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sweepCapacity,
      card_product, Nat.cast_mul, Nat.cast_pow, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun e _ => sum_le_sum fun j _ => ?_
    rw [show 2 * δ * ((↑(freeChecks R (sites e) j).card : ℝ) * (R:ℝ)^3 * bits e) =
        ∑ _y ∈ freeChecks R (sites e) j, (R:ℝ)^3 * (2*δ * bits e) by
          rw [sum_const, nsmul_eq_mul]; ring]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sub, ← sub_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (hb e)
    simpa only [map_smul, smul_eq_mul, div_eq_inv_mul] using
      (hproj d ((R:ℝ)⁻¹ • latticePoint x origin y) _).trans (sweepSnap_length hδ _)
  specialize h hp
  simp only [Pi.sub_apply] at h
  rw [integral_sub hex hint, integrated_sweep_flux x origin R hR sites hne bits a ha g
    hanti hg hs i hi hmax, integral_const, smul_eq_mul] at h
  unfold B at h
  linarith only [h]

end Q484.Spectral
