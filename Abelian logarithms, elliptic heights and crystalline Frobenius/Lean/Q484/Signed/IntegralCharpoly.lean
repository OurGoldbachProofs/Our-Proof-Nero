import Mathlib

namespace Q484.Signed
noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- Multiplication by X on K[X]/(f) in the ascending power basis. -/
def factorCompanion {K : Type*} [Field K] (f : Polynomial K) (hf : f.Monic) :
    Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
  Algebra.leftMulMatrix (AdjoinRoot.powerBasis hf.ne_zero).basis
    (AdjoinRoot.powerBasis hf.ne_zero).gen

theorem factorCompanion_charpoly {K : Type*} [Field K] (f : Polynomial K) (hf : f.Monic) :
    (factorCompanion f hf).charpoly = f := by
  exact (charpoly_leftMulMatrix (AdjoinRoot.powerBasis hf.ne_zero)).trans
    (AdjoinRoot.minpoly_powerBasis_gen_of_monic hf)

/-- The polynomial part of an elementary decomposition after inverting p.
Each step appends an actual quotient block and multiplies the integral
factor by the corresponding monic polynomial. -/
inductive IntegralBlocks (p : ℕ) [Fact p.Prime] :
    {ι : Type} → [Fintype ι] → [DecidableEq ι] →
    Matrix ι ι ℚ_[p] → Polynomial ℤ_[p] → Prop
  | empty : IntegralBlocks p (0 : Matrix (Fin 0) (Fin 0) ℚ_[p]) 1
  | cons {ι : Type} [Fintype ι] [DecidableEq ι]
      {A : Matrix ι ι ℚ_[p]} {g : Polynomial ℤ_[p]}
      (f : Polynomial ℤ_[p]) (hf : f.Monic) (tail : IntegralBlocks p A g) :
      IntegralBlocks p (Matrix.fromBlocks
        (factorCompanion _ (hf.map (algebraMap ℤ_[p] ℚ_[p]))) 0 0 A) (f * g)

theorem IntegralBlocks.charpoly {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℚ_[p]} {g : Polynomial ℤ_[p]} (h : IntegralBlocks p A g) :
    A.charpoly = g.map (algebraMap ℤ_[p] ℚ_[p]) := by
  induction h with
  | empty => simp [Matrix.charpoly]
  | cons f hf tail ih =>
    rw [Matrix.charpoly_fromBlocks_zero₁₂, factorCompanion_charpoly, ih, Polynomial.map_mul]

variable {D : Type*} [AddCommGroup D] [Module ℚ_[p] D]

/-- Rationalized elementary blocks of a pseudo-isomorphism and the integral
characteristic element. The p-primary factors contribute their total exponent μ. -/
def IntegralPresentation (E : Module.End ℚ_[p] D) (ξ : PowerSeries ℤ_[p]) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b : Module.Basis ι ℚ_[p] D)
    (g : Polynomial ℤ_[p]) (μ : ℕ),
    IntegralBlocks p (LinearMap.toMatrix b b E) g ∧
    Associated ξ (PowerSeries.C (p : ℤ_[p]) ^ μ * (g : PowerSeries ℤ_[p]))

theorem integral_charpoly [FiniteDimensional ℚ_[p] D]
    (E : Module.End ℚ_[p] D) (ξ : PowerSeries ℤ_[p]) (h : IntegralPresentation E ξ) :
    Associated (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) ξ) (E.charpoly : PowerSeries ℚ_[p]) := by
  obtain ⟨ι, fi, de, b, g, μ, hb, hξ⟩ := h
  rw [← E.charpoly_toMatrix b, hb.charpoly, Polynomial.polynomial_map_coe]
  refine (hξ.map (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]))).trans ?_
  rw [map_mul, map_pow, PowerSeries.map_C, map_natCast, mul_comm]
  apply associated_mul_unit_left
  exact (IsUnit.map PowerSeries.C (isUnit_iff_ne_zero.mpr
    (show (p : ℚ_[p]) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero))).pow μ

end
end Q484.Signed
