import Mathlib

namespace Q484.Crystal
open MvPowerSeries

theorem trace_transport_constant_step {σ K : Type*} [Field K] [CharZero K]
    (q : ℕ) (hq : q ≠ 0) (V F₀ : Matrix (Fin 2) (Fin 2) K)
    (prod : V * F₀ = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K))
    (F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (hF : F.map constantCoeff = F₀) :
    let U := ((q : K)⁻¹ • V).map (C : K →+* MvPowerSeries σ K)
    (∀ R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K), R.map constantCoeff = 1 →
      (U * R.map (expand q hq) * F).map constantCoeff = 1) ∧
      ∀ i : σ, U.map (pderiv i) = 0 := by
  intro U
  constructor
  · intro R hR
    have hu : U.map constantCoeff = (q : K)⁻¹ • V := by
      apply Matrix.ext
      intro i j
      exact constantCoeff_C (σ := σ) (((q : K)⁻¹ • V) i j)
    have hr : (R.map (expand q hq)).map constantCoeff = R.map constantCoeff := by
      apply Matrix.ext
      intro i j
      exact constantCoeff_expand q hq (R i j)
    rw [Matrix.map_mul,Matrix.map_mul,hu,hr,hR,hF,mul_one,Matrix.smul_mul,prod,
      smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq : (q : K) ≠ 0),one_smul]
  · intro i
    apply Matrix.ext
    intro j k
    exact pderiv_C

end Q484.Crystal

