import Q484.Readout.Continuous

namespace Q484.Quant
open MvPolynomial Q484.Readout

variable {ι : Type}

private theorem combine_functionals {σ K : Type} [Fintype σ] {k : ℕ}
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
theorem uniform_readout_bound (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : MvPolynomial ι ℚ) (H : ℝ), 0 ≤ H →
      f.totalDegree ≤ r → (∀ d ∈ f.support, ‖f.coeff d‖ ≤ H) →
      ∃ c : (Fin (Fintype.card ι * r) → Unit ⊕ ι ⊕ (ι × ι)) → ℚ,
        ‖continuousRationalFunctional ℂ c‖ ≤ B * H ∧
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
  refine ⟨∑ d ∈ box, ‖continuousRationalFunctional ℂ (c d)‖,
    Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro f H hH hr hcoeff
  have sub : f.support ⊆ box := by
    intro d hd
    let a : ι → Fin (r+1) := fun i => ⟨d i, Nat.lt_succ_of_le
      ((monomial_le_degreeOf i hd).trans ((degreeOf_le_totalDegree f i).trans hr))⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Finsupp.equivFunOnFinite.symm_apply_apply d⟩
  refine ⟨fun w => ∑ d ∈ f.support, f.coeff d * c d w, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [combine_functionals]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    refine Finset.sum_le_sum fun d hd => ?_
    rw [norm_mul, Complex.norm_ratCast]
    have hb := (continuousRationalFunctional ℂ (c d)).le_opNorm x
    exact (mul_le_mul (hcoeff d hd) hb (norm_nonneg _) hH).trans_eq (by ring)
  · intro K _ _ _ τ U z
    rw [combine_functionals]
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

theorem integer_readout_bound (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : MvPolynomial ι ℤ) (H : ℝ), 0 ≤ H →
      f.totalDegree ≤ r → (∀ d ∈ f.support, ‖f.coeff d‖ ≤ H) →
      ∃ c : (Fin (Fintype.card ι * r) → Unit ⊕ ι ⊕ (ι × ι)) → ℚ,
        ‖continuousRationalFunctional ℂ c‖ ≤ B * H ∧
        ∀ (K : Type) [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
          (τ : K) (U : Matrix ι ι K) (z : ι → K),
          continuousRationalFunctional K c (pureCoordinates _ (periodVector τ U z)) =
            U.det ^ r * aeval z (f.map (algebraMap ℤ ℚ)) := by
  obtain ⟨B, hB, hb⟩ := uniform_readout_bound ι r
  refine ⟨B, hB, ?_⟩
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

end Q484.Quant


