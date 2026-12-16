import Q484.PositiveSection.ZeroJetEval

namespace Q484.PositiveSection
open Q484.Local NumberField MvPolynomial
variable {F I J X T : Type*} [Field F] [NumberField F] [Fintype I]

theorem zeroJointEval (P : J → MvPolynomial I F) (d : ℕ) (H A B : ℝ)
    (hd : ∀ j, (P j).totalDegree ≤ d)
    (hc : jointEnvelope (K := F) (fun z => ∃ j a, (P j).coeff a = z) H)
    (coord : X → I → F) (arch : InfinitePlace F → X → Prop)
    (good : T → FinitePlace F → X → Prop)
    (hA : 0 ≤ A)
    (ha : ∀ w x, arch w x → ∀ i, ‖w.embedding (coord x i)‖ ≤ Real.exp A)
    (hb : ∀ t, ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ q, coefficientCost q g (fun _ => 0) ≤ B) ∧
      ∀ v x, good t v x → ∀ i, v (coord x i) ≤ Real.exp (g v))
    (family : X → F → Prop)
    (he : ∀ x z, family x z → z = 0 ∨ ∃ j, eval (coord x) (P j) = z) :
    ∃ (a : InfinitePlace F → ℝ) (f : T → FinitePlace F → ℝ),
      (∀ w, 0 ≤ a w) ∧ (∀ t v, 0 ≤ f t v) ∧
      (∀ t q, coefficientCost q (f t) a ≤
        H + (B + A) * d + Real.log (((d : ℝ) + 1)^Fintype.card I)) ∧
      (∀ w x, arch w x → ∀ z, family x z → ‖w.embedding z‖ ≤ Real.exp (a w)) ∧
      ∀ t v x, good t v x → ∀ z, family x z → v z ≤ Real.exp (f t v) := by
  classical
  obtain ⟨u,b,hu,hb₀,hc₀,run⟩ := zeroJetEval P d H hd hc
  choose g hg cost val using hb
  let L := Real.log (((d : ℝ) + 1)^Fintype.card I)
  have hL : 0 ≤ L := Real.log_nonneg (one_le_pow₀ (by simp))
  refine ⟨fun w => b w + A * d + L, fun t v => u v + g t v * d,
    fun w => add_nonneg (add_nonneg (hb₀ w) (mul_nonneg hA (by positivity))) hL,
    fun t v => add_nonneg (hu v) (mul_nonneg (hg t v) (by positivity)), ?_, ?_, ?_⟩
  · intro t q
    have hs : coefficientCost q (g t) (fun _ => A) ≤ B + A := by
      have h := cost t q
      simp only [coefficientCost, mul_zero, Finset.sum_const_zero, add_zero] at h
      simp only [coefficientCost, ← Finset.sum_mul, infinite_weight_normalized, one_mul]
      exact add_le_add h le_rfl
    have hscale : coefficientCost q (fun v => g t v * d) (fun _ => A * d) =
        coefficientCost q (g t) (fun _ => A) * d := by
      simp only [coefficientCost, add_mul, Finset.sum_mul, div_mul_eq_mul_div, mul_assoc]
    have hh : coefficientCost q (fun v => u v + g t v * d)
        (fun w => b w + A * d + L) =
        coefficientCost q u b + coefficientCost q (g t) (fun _ => A) * d + L := by
      rw [← hscale, ← coefficientCost_add]
      simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        infinite_weight_normalized, one_mul, add_assoc]
    rw [hh]
    exact add_le_add (add_le_add (hc₀ q) (mul_le_mul_of_nonneg_right hs (by positivity))) le_rfl
  · intro w x hx z hz
    rcases he x z hz with rfl | ⟨j,rfl⟩
    · rw [map_zero, norm_zero]
      exact (Real.exp_pos _).le
    · have h := (run (coord x)).2.2 w.embedding A hA (ha w x hx) j
      simpa only [InfinitePlace.mk_embedding] using h
  · intro t v x hx z hz
    rcases he x z hz with rfl | ⟨j,rfl⟩
    · rw [map_zero]
      exact (Real.exp_pos _).le
    · exact (run (coord x)).2.1 v (g t v) (hg t v) (val t v x hx) j

#print axioms zeroJointEval
end Q484.PositiveSection
