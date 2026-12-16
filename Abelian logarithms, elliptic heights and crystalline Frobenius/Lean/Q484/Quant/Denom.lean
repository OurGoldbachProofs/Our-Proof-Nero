import Q484.Readout.Continuous
import Q484.Stopping.Equation

namespace Q484.Quant
open MvPolynomial Q484.Readout

variable {ι : Type}

private theorem sum_lifts {σ K : Type} [Fintype σ] {k : ℕ}
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    (s : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → ℚ)
    (c : (ι →₀ ℕ) → (Fin k → σ) → ℚ) (x : (Fin k → σ) → K) :
    continuousRationalFunctional K (fun w => ∑ d ∈ s, a d * c d w) x =
      ∑ d ∈ s, (a d : K) * continuousRationalFunctional K (c d) x := by
  change (∑ w, ((∑ d ∈ s, a d * c d w : ℚ) : K) * x w) =
    ∑ d ∈ s, (a d : K) * ∑ w, (c d w : K) * x w
  simp only [Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- A fixed family of monomial lifts controls all rational polynomials of
degree at most r. The same coefficients work at every receiving place. -/
theorem rational_readout_denominator (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : MvPolynomial ι ℚ) (H : ℝ), 0 ≤ H →
      f.totalDegree ≤ r → (∀ d ∈ f.support, ‖f.coeff d‖ ≤ H) →
      (∀ d ∈ f.support, ∃ z : ℤ, f.coeff d = z) →
      ∃ c : (Fin (Fintype.card ι * r) → Unit ⊕ ι ⊕ (ι × ι)) → ℚ,
        (∀ w, ∃ a : ℤ, (D : ℚ) * c w = a) ∧ ‖continuousRationalFunctional ℂ c‖ ≤ B * H ∧
        ∀ (K : Type) [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
          (τ : K) (U : Matrix ι ι K) (z : ι → K),
          continuousRationalFunctional K c (pureCoordinates _ (periodVector τ U z)) =
            U.det ^ r * aeval z f := by
  classical
  let p (d : ι →₀ ℕ) : MvPolynomial ι ℚ :=
    if (monomial d (1 : ℚ)).totalDegree ≤ r then monomial d 1 else 0
  have hp (d : ι →₀ ℕ) : (p d).totalDegree ≤ r := by
    unfold p
    split
    · assumption
    · simp
  choose c hc using fun d => exists_continuous_rational_functional (p d) r (hp d)
  let box : Finset (ι →₀ ℕ) := Finset.univ.image fun a : ι → Fin (r+1) =>
    Finsupp.equivFunOnFinite.symm (fun i => (a i : ℕ))
  let D : ℕ := ∏ d ∈ box, ∏ w, (c d w).den
  have hdpos : 0 < D := Finset.prod_pos fun d _ =>
    Finset.prod_pos fun w _ => (c d w).den_pos
  refine ⟨D, hdpos, ∑ d ∈ box, ‖continuousRationalFunctional ℂ (c d)‖,
    Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro f H hH hr hcoeff hint
  have sub : f.support ⊆ box := by
    intro d hd
    let a : ι → Fin (r+1) := fun i => ⟨d i, Nat.lt_succ_of_le
      ((monomial_le_degreeOf i hd).trans ((degreeOf_le_totalDegree f i).trans hr))⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Finsupp.equivFunOnFinite.symm_apply_apply d⟩
  refine ⟨fun w => ∑ d ∈ f.support, f.coeff d * c d w, ?_, ?_, ?_⟩
  · intro w
    have hterm (d : ι →₀ ℕ) (hd : d ∈ f.support) :
        ∃ a : ℤ, (D : ℚ) * (f.coeff d * c d w) = a := by
      obtain ⟨z, hz⟩ := hint d hd
      have hdiv : (c d w).den ∣ D :=
        dvd_trans (Finset.dvd_prod_of_mem (fun u => (c d u).den) (Finset.mem_univ w))
          (Finset.dvd_prod_of_mem (fun e => ∏ u, (c e u).den) (sub hd))
      obtain ⟨m, hm⟩ := hdiv
      refine ⟨(m : ℤ) * z * (c d w).num, ?_⟩
      rw [hm, hz, Nat.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
        ← Rat.den_mul_eq_num]
      ring
    choose! a ha using hterm
    refine ⟨∑ d ∈ f.support, a d, ?_⟩
    rw [Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl ha
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [sum_lifts]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    refine Finset.sum_le_sum fun d hd => ?_
    rw [norm_mul, Complex.norm_ratCast]
    have hb := (continuousRationalFunctional ℂ (c d)).le_opNorm x
    exact (mul_le_mul (hcoeff d hd) hb (norm_nonneg _) hH).trans_eq (by ring)
  · intro K _ _ _ τ U z
    rw [sum_lifts]
    conv_rhs => rw [f.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have ht : (monomial d (1 : ℚ)).totalDegree ≤ r := by
      have hd' : d.sum (fun _ m => m) ≤ r :=
        le_trans (Finset.le_sup (f := fun e : ι →₀ ℕ => e.sum (fun _ m => m)) hd) hr
      simpa [totalDegree, support_monomial] using hd'
    rw [hc d K τ U z, show p d = monomial d 1 from ite_eq_left ht,
      aeval_monomial, aeval_monomial]
    simp
    ring

theorem integer_readout_denominator (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : MvPolynomial ι ℤ) (H : ℝ), 0 ≤ H →
      f.totalDegree ≤ r → (∀ d ∈ f.support, ‖f.coeff d‖ ≤ H) →
      ∃ c : (Fin (Fintype.card ι * r) → Unit ⊕ ι ⊕ (ι × ι)) → ℚ,
        (∀ w, ∃ a : ℤ, (D : ℚ) * c w = a) ∧ ‖continuousRationalFunctional ℂ c‖ ≤ B * H ∧
        ∀ (K : Type) [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
          (τ : K) (U : Matrix ι ι K) (z : ι → K),
          continuousRationalFunctional K c (pureCoordinates _ (periodVector τ U z)) =
            U.det ^ r * aeval z (f.map (algebraMap ℤ ℚ)) := by
  obtain ⟨D, hD, B, hB, hb⟩ := rational_readout_denominator ι r
  refine ⟨D, hD, B, hB, ?_⟩
  intro f H hH hr hcoeff
  have hi : Function.Injective (algebraMap ℤ ℚ) := by
    intro a b h
    simpa using h
  have hs := support_map_of_injective f hi
  apply hb _ H hH
  · unfold totalDegree
    rw [hs]
    exact hr
  · rw [hs]
    intro d hd
    rw [coeff_map]
    simpa using hcoeff d hd

  · intro d _
    exact ⟨f.coeff d, by simp [coeff_map]⟩

open Q484.Stopping

theorem integral_readout_bound (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : MvPolynomial ι ℤ) (H : ℝ), 0 ≤ H →
      f.totalDegree ≤ r → (∀ d ∈ f.support, ‖f.coeff d‖ ≤ H) →
      ∃ a : (Fin (Fintype.card ι * r) → Unit ⊕ ι ⊕ (ι × ι)) → ℤ,
        ‖(integralForm ℂ a).toContinuousLinearMap‖ ≤ B * H ∧
        ∀ (K : Type) [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
          (τ : K) (U : Matrix ι ι K) (z : ι → K),
          integralForm K a (pureCoordinates _ (periodVector τ U z)) =
            (D : K) * U.det ^ r * aeval z (f.map (algebraMap ℤ ℚ)) := by
  obtain ⟨D, hD, B, hB, hb⟩ := integer_readout_denominator ι r
  refine ⟨D, hD, D * B, by positivity, ?_⟩
  intro f H hH hr hcoeff
  obtain ⟨c, hc, hnorm, heval⟩ := hb f H hH hr hcoeff
  choose a ha using hc
  have heq (K : Type) [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
      (x : (Fin (Fintype.card ι * r) → Unit ⊕ ι ⊕ (ι × ι)) → K) :
      integralForm K a x = (D : K) * continuousRationalFunctional K c x := by
    change (∑ w, (a w : K) * x w) = (D : K) * ∑ w, (c w : K) * x w
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hw := congrArg (fun q : ℚ => (q : K)) (ha w)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at hw
    rw [← mul_assoc, hw]
  refine ⟨a, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖integralForm ℂ a x‖ ≤ _
    rw [heq, norm_mul, Complex.norm_natCast]
    have hx := (continuousRationalFunctional ℂ c).le_opNorm x
    exact (mul_le_mul_of_nonneg_left
      (hx.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))
      (Nat.cast_nonneg D)).trans_eq (by ring)
  · intro K _ _ _ τ U z
    rw [heq, heval, mul_assoc]

end Q484.Quant




