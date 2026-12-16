import Q484.Quant.Input
import Q484.Quant.Corollary

namespace Q484.Quant
open MvPolynomial

def stoppingDimension (n r : ℕ) : ℕ :=
  Nat.choose (1 + n + n^2 + n*r - 1) (n*r)

noncomputable def criticalExponent (n r : ℕ) : ℝ :=
  ((n*r : ℕ) : ℝ) ^ (stoppingDimension n r - 1) *
    ((stoppingDimension n r - 1).factorial : ℝ)

variable {ι M : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField M] [CharZero M] [IsUltrametricDist M]

def IntegralMeasure (z : ι → M) (r : ℕ) (E : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ q : MvPolynomial ι ℤ, q ≠ 0 → q.totalDegree ≤ r →
    ∀ H : ℝ, 2 ≤ H → (∀ m, |(q.coeff m : ℝ)| ≤ H) →
    0 < ‖eval z (MvPolynomial.map (algebraMap ℤ M) q)‖ ∧
    -Real.log ‖eval z (MvPolynomial.map (algebraMap ℤ M) q)‖ ≤
      (2 : ℝ) ^ (c * Real.log H ^ E)

def FieldMeasure (z : ι → M) (r d : ℕ) (E : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ {K L : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K]
      [Field L] [CharZero L] [IsAlgClosure ℚ L] [Fintype (K →ₐ[ℚ] L)]
      (e : L →+* M) (_ : L →+* ℂ) (i : K →ₐ[ℚ] L),
      Module.finrank ℚ K ≤ d → ∀ (f : MvPolynomial ι K) (H : ℝ), f ≠ 0 →
        f.totalDegree ≤ r → 2 ≤ H → (∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) →
        0 < ‖eval z (MvPolynomial.map (e.comp i.toRingHom) f)‖ ∧
        -Real.log ‖eval z (MvPolynomial.map (e.comp i.toRingHom) f)‖ ≤
          (2 : ℝ) ^ (A * Real.log H ^ E)

theorem integral_or_input (z : ι → M) (hz : AlgebraicIndependent ℚ z)
    (p : ℕ) (hp : p.Prime)
    (hnorm : ∀ x : ℤ, ‖(x : M)‖ = (padicNorm p (x : ℚ) : ℝ))
    {r : ℕ} (hr : 0 < r) {E : ℝ} (he : criticalExponent (Fintype.card ι) r < E) :
    IntegralMeasure z r E ∨
    Nonempty (QuantitativeInput r (stoppingDimension (Fintype.card ι) r) E z) := by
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
  apply failure_input _ _ _ z (by exact_mod_cast Nat.mul_pos (Fintype.card_pos (α := ι)) hr) he
    (fun x y => by
      simpa [dist_eq_norm_sub] using IsUltrametricDist.dist_triangle_max (x+y) y 0)
    p hp hnorm qual
  rintro ⟨c,hc,hbound⟩
  apply h
  refine ⟨c,hc,?_⟩
  intro f hf hd H hH hh
  rw [heq]
  exact ⟨norm_pos_iff.mpr (qual f hf hd),hbound f hf hd H hH hh⟩

/-- Corollary 5.3. The coefficient height in FieldMeasure is the Mahler
measure of the primitive irreducible polynomial raised to the reciprocal
of its degree. The new constant is uniform over coefficient fields. -/
theorem IntegralMeasure.toField {z : ι → M} {r d : ℕ} {E : ℝ}
    (h : IntegralMeasure z (d*r) E) (hE : 0 < E) : FieldMeasure z r d E := by
  obtain ⟨c,hc,hbound⟩ := h
  exact number_field_measure z r d hE hc hbound

theorem field_or_input (z : ι → M) (hz : AlgebraicIndependent ℚ z)
    (p : ℕ) (hp : p.Prime)
    (hnorm : ∀ x : ℤ, ‖(x : M)‖ = (padicNorm p (x : ℚ) : ℝ))
    {r d : ℕ} (hr : 2 ≤ r) (hd : 0 < d) {E : ℝ}
    (he : criticalExponent (Fintype.card ι) (d*r) < E) :
    (IntegralMeasure z (d*r) E ∧ FieldMeasure z r d E) ∨
    Nonempty (QuantitativeInput (d*r) (stoppingDimension (Fintype.card ι) (d*r)) E z) := by
  rcases integral_or_input z hz p hp hnorm (Nat.mul_pos hd (by omega : 0 < r)) he with h | h
  · left
    refine ⟨h,?_⟩
    have hE : 0 < E := lt_of_le_of_lt (by unfold criticalExponent; positivity) he
    exact h.toField hE
  · exact Or.inr h

end Q484.Quant
