import Q484.Readout.Assembly

namespace Q484.Readout

open Matrix MvPolynomial

variable {σ K : Type} [Fintype σ] [Field K] [CharZero K] {k : ℕ}

/-- Coordinates of a pure tensor in the ordered tensor basis. -/
def pureCoordinates (k : ℕ) (y : σ → K) (w : Fin k → σ) : K :=
  ∏ i, y (w i)

/-- Scalar extension to K of a rational linear form on tensor coordinates. -/
noncomputable def rationalFunctional (K : Type) [Field K] [CharZero K]
    (c : (Fin k → σ) → ℚ) : ((Fin k → σ) → K) →ₗ[K] K where
  toFun x := ∑ w, (c w : K) * x w
  map_add' := by
    intro x y
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => mul_left_comm _ _ _

theorem exists_rational_functional {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : MvPolynomial ι ℚ) (r : ℕ) (hr : f.totalDegree ≤ r) :
    ∃ c : (Fin (Fintype.card ι * r) → Unit ⊕ ι ⊕ (ι × ι)) → ℚ,
      ∀ (K : Type) [Field K] [CharZero K] (τ : K) (U : Matrix ι ι K) (z : ι → K),
      rationalFunctional K c (pureCoordinates _ (periodVector τ U z)) =
        U.det ^ r * aeval z f := by
  obtain ⟨c, hc⟩ := exists_tensor_readout f r hr
  exact ⟨c, hc⟩

end Q484.Readout
