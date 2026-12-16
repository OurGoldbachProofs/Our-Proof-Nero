import Q484.Signed.KummerPadicFixed
import Q484.Signed.KummerLocalFormula
import Q484.Signed.WeierstrassDivision

namespace Q484.Signed
open Q484.Geometry WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj TensorProduct

variable (p : ℕ) [Fact p.Prime]
local notation "Kp" => ℚ_[p]
local notation "Lp" => AlgebraicClosure Kp
local notation "Dp" => (Lp ≃ₐ[Kp] Lp)

variable (E : WeierstrassCurve.Affine ℚ) [DecidableEq ℚ_[p]] [DecidableEq (AlgebraicClosure ℚ_[p])]
    (A : AbelianVariety ℚ) (t : A.pointsOver (AlgebraicClosure ℚ_[p]) ≃+ Point (E.baseChange (AlgebraicClosure ℚ_[p])))
    (milne : A.MilneFiniteFlat)

include t milne in
theorem kummerPadicDivision (n : ℕ) (z : Point (E.baseChange Lp)) :
    ∃ y, p ^ n • y = z :=
  weierstrass_divide_over E A t.toAddMonoidHom t.surjective milne p n z

include t milne in
theorem kummerPadicFormula :
    let V := Point (E.baseChange Lp)
    letI := kummerLocalAction E (kummerPadicAction p)
    letI := galoisPrimaryAction p V Dp
    let M := ↥(galoisPrimary p V)
    ∃ f : (Point (E.baseChange Kp) ⊗[ℤ] kummerPrimary p) →+
        ((Dp → M) ⧸ (signedCoboundary Dp M).range),
      ∀ n x y (c : Dp → M), p ^ n • y = kummerPadicPoint p E x →
        (∀ g : Dp, (c g).val = g • y - y) →
        QuotientAddGroup.mk c = f (x ⊗ₜ[ℤ] kummerFraction p n) := by
  letI := kummerLocalAction E (kummerPadicAction p)
  exact local_kummer_primary_formula (G := Dp) p (kummerPadicPoint p E)
    (kummerPadicPoint_injective p E) (kummerPadicPoint_range p E)
    (fun n x => kummerPadicDivision p E A t milne n (kummerPadicPoint p E x))

end Q484.Signed
