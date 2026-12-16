import Q484.Quant.Reduction

namespace Q484.Quant
open Filter MvPolynomial Asymptotics

variable {ι M : Type} [Fintype ι] [DecidableEq ι]
    [NormedField M] [CharZero M] {r u : ℕ} {E : ℝ} {z : ι → M}

/-- Retain the strict counterexample inequality before using the jet map. -/
def QuantitativeInput.SmallValue (x : QuantitativeInput r u E z) : Prop :=
  ∀ n, 0 < ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))‖ ∧
    (2 : ℝ) ^ (Real.log (coeffHeight (x.f n)) ^ E) <
      -Real.log ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))‖

theorem QuantitativeInput.SmallValue.accuracy {x : QuantitativeInput r u E z}
    (hs : x.SmallValue) {e : ℝ} (he : 0 < e) (hg : e < E)
    (P A : ℕ → ℝ) (B : ℝ) (hB : 0 < B) (hP : ∀ᶠ n in atTop, 0 < P n)
    (hlog : (fun n => Real.log (P n)) =O[atTop]
      (fun n => Real.log (coeffHeight (x.f n)) ^ e))
    (hA : ∀ᶠ n in atTop, 0 < A n ∧ Real.log (A n) ≤ B * Real.log (coeffHeight (x.f n))) :
    ∀ᶠ n in atTop, ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))‖ * A n ≤
      (2 : ℝ) ^ (-40 * P n) := by
  exact quotient_accuracy x.hH he hg hP hlog B hB hA (Eventually.of_forall hs)

theorem QuantitativeInput.SmallValue.unscaled {x : QuantitativeInput r u E z}
    (hs : x.SmallValue) {e : ℝ} (he : 0 < e) (hg : e < E)
    (P : ℕ → ℝ) (hP : ∀ᶠ n in atTop, 0 < P n)
    (hlog : (fun n => Real.log (P n)) =O[atTop]
      (fun n => Real.log (coeffHeight (x.f n)) ^ e)) :
    ∀ᶠ n in atTop, ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))‖ ≤
      (2 : ℝ) ^ (-40 * P n) := by
  have hA : ∀ᶠ n in atTop, (0 : ℝ) < 1 ∧
      Real.log 1 ≤ 1 * Real.log (coeffHeight (x.f n)) := by
    filter_upwards [x.hH.eventually (eventually_ge_atTop 1)] with n hn
    exact ⟨zero_lt_one, by simpa using Real.log_nonneg hn⟩
  simpa only [mul_one] using hs.accuracy he hg P (fun _ => 1) 1 zero_lt_one hP hlog hA

variable [Nonempty ι] [IsUltrametricDist M]

theorem integral_or_small_input (z : ι → M) (hz : AlgebraicIndependent ℚ z)
    (p : ℕ) (hp : p.Prime)
    (hnorm : ∀ x : ℤ, ‖(x : M)‖ = (padicNorm p (x : ℚ) : ℝ))
    {r : ℕ} (hr : 0 < r) {E : ℝ} (he : criticalExponent (Fintype.card ι) r < E) :
    IntegralMeasure z r E ∨
    ∃ x : QuantitativeInput r (stoppingDimension (Fintype.card ι) r) E z, x.SmallValue := by
  have qual (f : MvPolynomial ι ℤ) (hf : f ≠ 0) (_ : f.totalDegree ≤ r) :
      aeval z (MvPolynomial.map (algebraMap ℤ ℚ) f) ≠ 0 := by
    intro h
    have hi := algebraicIndependent_iff_injective_aeval.mp hz
    exact hf (MvPolynomial.map_injective (algebraMap ℤ ℚ)
      (FaithfulSMul.algebraMap_injective ℤ ℚ)
      ((hi (h.trans (map_zero _).symm)).trans (map_zero _).symm))
  have heq (f : MvPolynomial ι ℤ) :
      eval z (MvPolynomial.map (algebraMap ℤ M) f) =
        aeval z (MvPolynomial.map (algebraMap ℤ ℚ) f) := by
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f i hf => simp only [map_mul,map_X,aeval_X,eval_X,hf]
  apply or_iff_not_imp_left.mpr
  intro h
  have fail : ¬ ∃ c : ℝ, 0 < c ∧ ∀ f : MvPolynomial ι ℤ,
      f ≠ 0 → f.totalDegree ≤ r → ∀ H : ℝ, 2 ≤ H →
      (∀ m, |(f.coeff m : ℝ)| ≤ H) →
      -Real.log ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) f)‖ ≤
        (2 : ℝ) ^ (c * Real.log H ^ E) := by
    rintro ⟨c,hc,hbound⟩
    apply h
    refine ⟨c,hc,?_⟩
    intro f hf hd H hH hh
    rw [heq]
    exact ⟨norm_pos_iff.mpr (qual f hf hd),hbound f hf hd H hH hh⟩
  have hE : 0 ≤ E := le_trans (by unfold criticalExponent; positivity) he.le
  have hk : 0 < ((Fintype.card ι * r : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Fintype.card_pos (α := ι)) hr
  unfold criticalExponent at he
  obtain ⟨θ,ε,ht,ht',hg,hgap⟩ := exists_precision_parameters
    (u := stoppingDimension (Fintype.card ι) r) he
  obtain ⟨f,hH,hbad⟩ := integral_countersequence r hE
    (fun f => -Real.log ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) f)‖) fail
  have hf : ∀ n, f n ≠ 0 ∧ (f n).totalDegree ≤ r :=
    fun n => ⟨(hbad n).1, (hbad n).2.1⟩
  obtain ⟨S,D,B,hD,hB,hprep⟩ := prepare_readout ι r
  choose a ha hne hb hrep using fun n => hprep (f n) (hf n).1 (hf n).2
  choose c hbound hread using hrep
  have hsmall : ∀ n, 0 < ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (f n))‖ ∧
      (2 : ℝ) ^ (Real.log (coeffHeight (f n)) ^ E) <
      -Real.log ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (f n))‖ :=
    fun n => ⟨norm_pos_iff.mpr (qual _ (hf n).1 (hf n).2), (hbad n).2.2.2⟩
  refine ⟨⟨θ,ε,ht,ht',hg,hgap,f,hH,hf,S,a,ha,hne,D,hD,B,hB,c,hbound,hread,?_⟩,hsmall⟩
  apply jet_sequence _ S z (fun x y => by
    simpa [dist_eq_norm_sub] using IsUltrametricDist.dist_triangle_max (x+y) y 0)
    p hp hnorm f a ha hne hb hH
  intro P A C hC hP hlog hA
  exact quotient_accuracy hH (by positivity) hgap hP hlog C hC hA
    (Eventually.of_forall hsmall)

end Q484.Quant
