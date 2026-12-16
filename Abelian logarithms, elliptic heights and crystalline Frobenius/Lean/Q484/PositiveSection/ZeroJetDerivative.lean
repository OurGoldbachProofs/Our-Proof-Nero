import Q484.PositiveSection.ZeroJetFlow

namespace Q484.PositiveSection
open Q484.Local Q484.Readout NumberField MvPolynomial

variable {F I U : Type*} [Field F] [NumberField F] {l : ℕ}

private theorem zeroJetCost (s : Finset (FinitePlace F))
    (f g : FinitePlace F → ℝ) (a b : InfinitePlace F → ℝ) (D E k : ℝ) :
    coefficientCost s (fun v => f v + k * g v)
      (fun v => a v + D + k * (b v + E)) =
      coefficientCost s f a + D + k * (coefficientCost s g b + E) := by
  have add (p : FinitePlace F → ℝ) (q : InfinitePlace F → ℝ) (c : ℝ) :
      coefficientCost s p (fun v => q v + c) = coefficientCost s p q + c := by
    simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      infinite_weight_normalized, one_mul, add_assoc]
  have scale (p : FinitePlace F → ℝ) (q : InfinitePlace F → ℝ) :
      coefficientCost s (fun v => k * p v) (fun v => k * q v) = k * coefficientCost s p q := by
    unfold coefficientCost
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun v _ => mul_div_assoc _ _ _
    · exact Finset.sum_congr rfl fun v _ => mul_left_comm _ _ _
  rw [coefficientCost_add, add, scale, add]

variable [Fintype I]

theorem zeroJetDerivative (W : Fin l → I → MvPolynomial I F) (q : U → MvPolynomial I F)
    (K d e : ℕ) (H G : ℝ) (hd : ∀ u, (q u).totalDegree ≤ d)
    (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hP : jointEnvelope (K := F) (fun z => ∃ u j, (q u).coeff j = z) H)
    (hW : jointEnvelope (K := F) (fun z => ∃ i j a, (W i j).coeff a = z) G) :
    let P := fun (n : ℕ) (a : Fin n → Fin l) (u : U) =>
      wordDeriv (fun i p => ∑ j, W i j * pderiv j p) a (q u)
    (∀ n ≤ K, ∀ a u, (P n a u).totalDegree ≤ d + K*e) ∧
    jointEnvelope (K := F) (fun z => ∃ n ≤ K, ∃ a u j, (P n a u).coeff j = z)
      (H + Real.log (((d:ℝ)+1)^Fintype.card I) +
        K * (G + Real.log ((((Fintype.card I:ℝ)+1)*((e:ℝ)+1)^Fintype.card I) *
          (((d+K*e:ℕ):ℝ)+1)))) := by
  intro P
  obtain ⟨f,a,hf,ha,hpf,hpa,hpc⟩ := hP
  obtain ⟨g,b,hg,hb,hwf,hwa,hwc⟩ := hW
  obtain ⟨deg,fin,arch⟩ := zeroJetFlow W q K d e hd he f g a b hg hb
    (fun v u m => hpf v _ ⟨u,m,rfl⟩) (fun v i j m => hwf v _ ⟨i,j,m,rfl⟩)
    (fun v u m => hpa v _ ⟨u,m,rfl⟩) (fun v i j m => hwa v _ ⟨i,j,m,rfl⟩)
  let D := Real.log (((d:ℝ)+1)^Fintype.card I)
  let E := Real.log ((((Fintype.card I:ℝ)+1)*((e:ℝ)+1)^Fintype.card I) * (((d+K*e:ℕ):ℝ)+1))
  have hD : 0 ≤ D := Real.log_nonneg (one_le_pow₀ (by simp))
  have hE : 0 ≤ E := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by simp))) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  refine ⟨deg, fun v => f v + K * g v, fun v => a v + D + K * (b v + E),
    fun v => add_nonneg (hf v) (mul_nonneg (Nat.cast_nonneg _) (hg v)),
    fun v => add_nonneg (add_nonneg (ha v) hD)
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hb v) hE)), ?_, ?_, ?_⟩
  · rintro v _ ⟨n, hn, w, u, m, rfl⟩
    exact fin v n hn w u m
  · rintro v _ ⟨n, hn, w, u, m, rfl⟩
    exact arch v n hn w u m
  · intro s
    rw [zeroJetCost]
    exact add_le_add (add_le_add (hpc s) le_rfl) (mul_le_mul_of_nonneg_left
      (add_le_add (hwc s) le_rfl) (Nat.cast_nonneg _))

end Q484.PositiveSection
#print axioms Q484.PositiveSection.zeroJetDerivative


