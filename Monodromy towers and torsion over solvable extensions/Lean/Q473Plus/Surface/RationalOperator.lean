import Q473Plus.Surface.Continuous

namespace Q473Plus.Surface
open Matrix
variable {p : ℕ} [Fact p.Prime]

noncomputable def rationalVector (p : ℕ) [Fact p.Prime] :
    (Fin 4 → ℤ_[p]) →+ (Fin 4 → ℚ_[p]) where
  toFun X i := (X i : ℚ_[p])
  map_zero' := by ext i; simp
  map_add' X Y := by ext i; simp

theorem rationalVector_continuous (p : ℕ) [Fact p.Prime] : Continuous (rationalVector p) := by
  apply continuous_pi
  intro i
  exact continuous_subtype_val.comp (continuous_apply i)

theorem rationalVector_inj (p : ℕ) [Fact p.Prime] : Function.Injective (rationalVector p) := by
  intro X Y e
  exact funext fun i => Subtype.ext (congrFun e i)

noncomputable def rationalOperator (p : ℕ) [Fact p.Prime] :
    Matrix (Fin 4) (Fin 4) ℤ_[p] →ₗ[ℤ_[p]]
      ((Fin 4 → ℚ_[p]) →L[ℚ_[p]] (Fin 4 → ℚ_[p])) where
  toFun M := (Matrix.toLin' ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix M)).toContinuousLinearMap
  map_add' M N := by
    ext X i
    change (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (M+N)) *ᵥ X) i = _
    rw [map_add,add_mulVec]
    rfl
  map_smul' a M := by
    ext X i
    change (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (a • M)) *ᵥ X) i =
      a • (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix M) *ᵥ X) i
    rw [Algebra.smul_def a ((((algebraMap ℤ_[p] ℚ_[p]).mapMatrix M) *ᵥ X) i)]
    simp [mulVec,dotProduct,mul_assoc,Finset.mul_sum]

theorem rationalOperator_apply (M : Matrix (Fin 4) (Fin 4) ℤ_[p]) (X : Fin 4 → ℤ_[p]) :
    rationalOperator p M (rationalVector p X) = rationalVector p (M *ᵥ X) := by
  ext i
  change (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix M) *ᵥ (rationalVector p X)) i =
    algebraMap ℤ_[p] ℚ_[p] ((M *ᵥ X) i)
  simp [mulVec,dotProduct,rationalVector]

theorem rationalOperator_pow (X : Fin 4 → ℤ_[p]) (M : Matrix (Fin 4) (Fin 4) ℤ_[p]) (n : ℕ) :
    (rationalOperator p M ^ n) (rationalVector p X) = rationalVector p (M^n *ᵥ X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' M,← mulVec_mulVec]
    change rationalOperator p M ((rationalOperator p M ^ n) (rationalVector p X)) = _
    rw [ih,rationalOperator_apply]

theorem rationalOperator_inj (p : ℕ) [Fact p.Prime] : Function.Injective (rationalOperator p) := by
  intro M N h
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro X
  apply rationalVector_inj p
  change rationalVector p (M *ᵥ X) = rationalVector p (N *ᵥ X)
  rw [← rationalOperator_apply,← rationalOperator_apply,h]

end Q473Plus.Surface

