import Q484.Quant.Exclusion
import Q484.Stopping.Complexify
import Q484.Stopping.SectionRank

namespace Q484.Quant
open Filter Q484.Main Q484.Readout Q484.Stopping MvPolynomial Module

theorem rational_section_witness {κ : Type} [Fintype κ] (F : Set (κ → ℤ)) (g : κ → ℤ)
    (h : ∃ y ∈ equationSpace ℂ F, integralForm ℂ g y ≠ 0) :
    ∃ y ∈ equationSpace ℚ F, integralForm ℚ g y ≠ 0 := by
  by_contra! hz
  have hk : equationSpace ℂ F ≤ LinearMap.ker (integralForm ℂ g) := by
    rw [equationSpace_complexify]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, integralForm_rat_complex, hz v hv, Rat.cast_zero]
  obtain ⟨y,hy,hn⟩ := h
  exact hn (LinearMap.mem_ker.mp (hk hy))

namespace QuantitativeInput
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {r u : ℕ} {E : ℝ} {z : ι → K} (x : QuantitativeInput r u E z)

theorem section_witness {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (hu : U.det ≠ 0)
    (b : ι → ℂ) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2*n →
    ∀ j, coeffHeight (x.f j) ≤ (m:ℝ)^D →
    ∀ W : Submodule ℂ (PowerSpace ι (Fintype.card ι * r)),
    (∀ v : ι → ℂ, ∀ y ∈ W, tensorShear (Fintype.card ι * r) v y ∈ W) →
    Metric.infDist (sample (Fintype.card ι * r) τ U b) (W : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ →
    ∃ y ∈ W, x.form j y ≠ 0 := by
  have hc : (x.D : ℂ) * U.det ^ r ≠ 0 :=
    mul_ne_zero (by exact_mod_cast x.hD.ne') (pow_ne_zero _ hu)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (anchors_uniform (Fintype.card ι * r) τ U b x.anchors (D+1) (norm_pos_iff.mpr hc))
  filter_upwards [eventually_ge_atTop 32, eventually_ge_atTop (D+1),
    eventually_ge_atTop N, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop x.B)] with n hn he hn' hB
  intro m hl hm j hH W hs hclose
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hnorm : ‖x.form j‖ ≤ (m:ℝ)^(D+1) := by
    rw [pow_succ']
    exact (x.bound j).trans (mul_le_mul (hB.trans (Nat.cast_le.mpr hl)) hH
      (le_trans (by norm_num : (0:ℝ) ≤ 2) (coeffHeight_min _)) (by positivity))
  let a : ι → ℂ := fun i => (x.a j i : ℂ)
  have hval : ‖(x.D : ℂ) * U.det ^ r‖ ≤
      ‖x.form j (sample (Fintype.card ι * r) τ U a)‖ := by
    change _ ≤ ‖integralForm ℂ (x.c j) (pureCoordinates _ (periodVector τ U a))‖
    conv_rhs => rw [x.read, norm_mul]
    apply le_mul_of_one_le_right (norm_nonneg _)
    unfold a
    rw [rationalEvalAnchor, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (x.hne j)
  have hpow : (m : ℝ) ≤ (m : ℝ)^(D+1) := by
    simpa using pow_le_pow_right₀ h1 (show 1 ≤ D+1 by omega)
  obtain ⟨hM,hp,_,ha,ht⟩ :=
    hN m (hn'.trans hl) (x.a j) (x.ha j) _ hpow le_rfl _ hnorm hval
  obtain ⟨v,hv,hsmall,_⟩ := near_space W _ hn hl hm he hclose
  let T := translate (Fintype.card ι * r) τ U b a
  refine ⟨T v, hs _ v hv, ?_⟩
  intro hz
  have hloss := anchor_loss hM (norm_nonneg _) ha (norm_nonneg _) hp ht hsmall
  have hb : ‖x.form j (sample (Fintype.card ι * r) τ U a)‖ ≤
      ‖x.form j‖ * (‖T‖ * ‖sample (Fintype.card ι * r) τ U b - v‖) := by
    rw [sample_eq_translate _ hτ U b a]
    have heq : x.form j (T (sample (Fintype.card ι * r) τ U b - v)) =
        x.form j (T (sample (Fintype.card ι * r) τ U b)) := by
      rw [map_sub, map_sub, hz, sub_zero]
    exact (congrArg norm heq.symm).le.trans (((x.form j).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)))
  change ‖x.form j‖ * (‖T‖ * ‖sample (Fintype.card ι * r) τ U b - v‖) <
    ‖x.form j (sample (Fintype.card ι * r) τ U a)‖ / 2 at hloss
  linarith [norm_nonneg (x.form j (sample (Fintype.card ι * r) τ U a))]

theorem section_rank {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (hu : U.det ≠ 0)
    (b : ι → ℂ) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2*n →
    ∀ j, coeffHeight (x.f j) ≤ (m:ℝ)^D →
    ∀ F : Set ((Fin (Fintype.card ι * r) → Letter ι) → ℤ),
    (∀ v : ι → ℂ, ∀ y ∈ equationSpace ℂ F,
      tensorShear (Fintype.card ι * r) v y ∈ equationSpace ℂ F) →
    Metric.infDist (sample (Fintype.card ι * r) τ U b) (equationSpace ℂ F : Set _) ≤
      ((2:ℝ)^(n^5))⁻¹ →
    (∃ y ∈ equationSpace ℚ F, integralForm ℚ (x.c j) y ≠ 0) ∧
    finrank ℚ (equationSpace ℚ F ⊓ LinearMap.ker (integralForm ℚ (x.c j)) : Submodule ℚ ((Fin (Fintype.card ι * r) → Letter ι) → ℚ)) <
      finrank ℚ (equationSpace ℚ F) := by
  filter_upwards [x.section_witness hτ U hu b D] with n hn
  intro m hl hm j hH F hs hc
  have h := rational_section_witness F (x.c j) (hn m hl hm j hH _ hs hc)
  exact ⟨h, section_dimension _ _ h⟩

end QuantitativeInput
end Q484.Quant


