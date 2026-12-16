import Q484.JointCrystal.CurveComplexBetti
import Q484.Height.WeierstrassAction

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine Q484.Geometry Q484.Readout

/-- A single choice of logarithms supplies every prime tower. -/
theorem curveComplexLifts {I E C : Type*} [AddCommGroup E] [AddCommGroup C]
    (f : E →+ C) (hf : Function.Injective f)
    (desc : ∀ m : ℕ, m ≠ 0 → ∀ z p, m • z = f p → ∃ q, f q = z)
    (exp : ℂ →+ C) (hexp : Function.Surjective exp) (P : I → E) :
    ∃ tower : Nat.Primes → ℕ → I → E,
      (∀ l i, l.val • tower l 0 i = P i) ∧
      (∀ l n i, l.val • tower l (n+1) i = tower l n i) := by
  choose v hv using fun i => hexp (f (P i))
  have lifts (l : Nat.Primes) (n : ℕ) (i : I) :
      ∃ q, f q = exp (((l.val ^ (n+1) : ℕ) : ℚ)⁻¹ • v i) := by
    have hn := pow_ne_zero (n+1) l.property.ne_zero
    apply desc _ hn _ (P i)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul, hv]
  choose tower ht using lifts
  refine ⟨tower, ?_, ?_⟩
  · intro l i
    apply hf
    rw [map_nsmul, ht, pow_one, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr l.property.ne_zero), one_smul, hv]
  · intro l n i
    apply hf
    have hp : (l.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr l.property.ne_zero
    rw [map_nsmul, ht, ht, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      pow_succ l.val (n+1), Nat.cast_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]

theorem curveComplexTower {I K L : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] [Algebra L ℂ] [Algebra K ℂ]
    [IsScalarTower K L ℂ] [IsAlgClosed L]
    (W : WeierstrassCurve.Affine K) (A : AbelianVariety K)
    (b : A.pointsOver L ≃+ Point (W.baseChange L))
    (c : A.pointsOver ℂ ≃+ Point ((W.baseChange L).baseChange ℂ))
    (hfin : ∀ m : ℕ, m ≠ 0 → IsFinite (A.multiplication m).left)
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (hexp : Function.Surjective exp)
    (P : I → W.Point) :
    ∃ tower : Nat.Primes → ℕ → I → Point (W.baseChange L),
      (∀ l i, l.val • tower l 0 i = weierstrassBasePoint W L (P i)) ∧
      (∀ l n i, l.val • tower l (n+1) i = tower l n i) ∧
      (∀ m : ℕ, 0 < m → Function.Surjective (fun a : Point (W.baseChange L) => m • a)) := by
  obtain ⟨tower, start, step⟩ := curveComplexLifts _ (curveComplexMap_injective W A b c)
    (fun m hm => curveComplexMap_descends W A b c (hfin m hm)) exp hexp
    (fun i => weierstrassBasePoint W L (P i))
  exact ⟨tower, start, step, fun m hm =>
    curveComplexMap_surjective_nsmul W A b c exp hexp hm.ne' (hfin m hm.ne')⟩

end Q484.JointCrystal
