import Q484.Spectral.HalfPerimeter
import Q484.Spectral.FluxIntegral

namespace Q484.Spectral
open MeasureTheory
noncomputable section

def sweepSnap (δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (⌊p.1 / δ⌋ * δ, ⌊p.2 / δ⌋ * δ)

def sweepMesh (B δ : ℝ) : Finset (ℝ × ℝ) :=
  let J := Finset.Icc ⌊-B / δ⌋ ⌊B / δ⌋
  (J ×ˢ J).image (fun p => ((p.1 : ℝ) * δ, (p.2 : ℝ) * δ))

theorem sweepSnap_mem {B δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ)
    (hx : |p.1| ≤ B) (hy : |p.2| ≤ B) : sweepSnap δ p ∈ sweepMesh B δ := by
  have aux (x : ℝ) (h : |x| ≤ B) : ⌊x / δ⌋ ∈ Finset.Icc ⌊-B / δ⌋ ⌊B / δ⌋ := by
    obtain ⟨l,u⟩ := abs_le.mp h
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right l hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right u hδ.le)⟩
  exact Finset.mem_image.mpr ⟨(⌊p.1 / δ⌋, ⌊p.2 / δ⌋),
    Finset.mem_product.mpr ⟨aux _ hx, aux _ hy⟩, rfl⟩

theorem sweepMesh_nonempty {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    (sweepMesh B δ).Nonempty :=
  ⟨_, sweepSnap_mem hδ (0,0) (by simpa using hB) (by simpa using hB)⟩

theorem sweepMesh_reached {r R : ℕ} (hR : 0 < R) (x : Fin r → ℝ × ℝ)
    (origin : ℝ × ℝ) (sites : Finset (Fin r)) (y : Fin r → ℕ)
    (hy : y ∈ reachedChecks R sites) {δ : ℝ} (hδ : 0 < δ) :
    sweepSnap δ ((R : ℝ)⁻¹ • latticePoint x origin y) ∈
      sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hi
  have h (j : Fin r) : checkAt i o j ≤ R := by
    have hj := (o j).isLt
    unfold checkAt
    split <;> omega
  have hu : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hn : ‖(R : ℝ)⁻¹ • latticePoint x origin (checkAt i o)‖ ≤
      ‖origin‖ + ∑ j, ‖x j‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (R : ℝ)⁻¹),
      inv_mul_le_iff₀ (by positivity : (0 : ℝ) < R), mul_add, Finset.mul_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact le_mul_of_one_le_left (norm_nonneg _) hu
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact norm_nsmul_le.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h j) (norm_nonneg _))
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hn
  exact sweepSnap_mem hδ _ hn.1 hn.2

private theorem snapCoord {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |x - ⌊x / δ⌋ * δ| ≤ δ := by
  have l := (le_div_iff₀ hδ).mp (Int.floor_le (x / δ))
  have u := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x / δ))
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  linarith

theorem sweepSnap_length {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) :
    cartesianLength p (sweepSnap δ p) ≤ 2 * δ := by
  have h (x : ℝ) := pow_le_pow_left₀ (abs_nonneg _) (snapCoord hδ x) 2
  simp only [sq_abs] at h
  unfold cartesianLength sweepSnap
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · dsimp
    nlinarith [h p.1, h p.2]

variable {I : Type*} {δ : ℝ}

theorem sweepMesh_transport (hδ : 0 < δ) (J : Finset I) (p : I → ℝ × ℝ)
    (bits : I → ℝ) (hb : ∀ i, 0 ≤ bits i) :
    ∑ i ∈ J, cartesianLength (p i) (sweepSnap δ (p i)) * bits i ≤
      2 * δ * ∑ i ∈ J, bits i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sweepSnap_length hδ _) (hb i)

def sweepProjection (g p : ℝ × ℝ) : ℝ := g.1 * p.1 + g.2 * p.2

theorem sweepMesh_flux (hδ : 0 < δ) (J : Finset I) (p : I → ℝ × ℝ)
    (bits : I → ℝ) (hb : ∀ i, 0 ≤ bits i) (g : ℝ × ℝ)
    (hx : |g.1| ≤ 1) (hy : |g.2| ≤ 1) :
    |(∑ i ∈ J, sweepProjection g (p i) * bits i) -
      ∑ i ∈ J, sweepProjection g (sweepSnap δ (p i)) * bits i| ≤
      2 * δ * ∑ i ∈ J, bits i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (hb i)]
  apply mul_le_mul_of_nonneg_right _ (hb i)
  have aux (a x : ℝ) (ha : |a| ≤ 1) :
      |a * (x - ⌊x / δ⌋ * δ)| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans
      (by rw [one_mul]; exact snapCoord hδ x)
  unfold sweepProjection sweepSnap
  dsimp
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (aux _ _ hx) (aux _ _ hy))

theorem sweepMesh_integral {D : Type*} [MeasurableSpace D] {μ : Measure D}
    [IsFiniteMeasure μ] (hδ : 0 < δ) (J : D → Finset I) (p : I → ℝ × ℝ)
    (bits : I → ℝ) (hb : ∀ i, 0 ≤ bits i) (g : D → ℝ × ℝ)
    (hx : ∀ d, |(g d).1| ≤ 1) (hy : ∀ d, |(g d).2| ≤ 1)
    (B : ℝ) (hB : ∀ d, ∑ i ∈ J d, bits i ≤ B)
    (h : ∀ q : I → ℝ × ℝ, Integrable (fun d => ∑ i ∈ J d,
      sweepProjection (g d) (q i) * bits i) μ) :
    |(∫ d, ∑ i ∈ J d, sweepProjection (g d) (p i) * bits i ∂μ) -
      ∫ d, ∑ i ∈ J d, sweepProjection (g d) (sweepSnap δ (p i)) * bits i ∂μ| ≤
      μ.real Set.univ * (2 * δ * B) := by
  have hsub := (h p).sub (h (fun i => sweepSnap δ (p i)))
  rw [← integral_sub (h p) (h (fun i => sweepSnap δ (p i)))]
  refine abs_integral_le_integral_abs.trans ?_
  have hm := integral_mono hsub.abs (integrable_const (μ := μ) (2 * δ * B))
    (fun d => (sweepMesh_flux hδ (J d) p bits hb (g d) (hx d) (hy d)).trans
      (mul_le_mul_of_nonneg_left (hB d) (by positivity)))
  simp only [Pi.sub_apply, integral_const, smul_eq_mul] at hm
  exact hm

end
end Q484.Spectral
