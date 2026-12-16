import Q484.Geometry.Milne
import Q484.Height.WeierstrassAction

namespace Q484.Signed
open Q484.Geometry WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

/-- Milne, Abelian Varieties, Theorem 8.2, via the finite-flat scheme
multiplication theorem. A surjective comparison on geometric points suffices. -/
theorem weierstrass_divide_over {K L : Type} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] [DecidableEq L] (E : WeierstrassCurve.Affine K)
    (A : AbelianVariety K) (t : A.pointsOver L →+ Point (E.baseChange L))
    (ht : Function.Surjective t) (milne : A.MilneFiniteFlat)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Point (E.baseChange L)) :
    ∃ y, p ^ n • y = z := by
  obtain ⟨x, rfl⟩ := ht z
  obtain ⟨y, hy⟩ := A.milne_surjective_over L milne (p ^ n)
    (pow_pos (Fact.out : p.Prime).pos n) x
  exact ⟨t y, (map_nsmul t (p ^ n) y).symm.trans (congrArg t hy)⟩

local notation "Ω" => AlgebraicClosure ℚ

theorem weierstrass_divide [DecidableEq Ω] (E : WeierstrassCurve.Affine ℚ)
    (A : AbelianVariety ℚ) (t : A.pointsOver Ω ≃+ Point (E.baseChange Ω))
    (milne : A.MilneFiniteFlat) (p : ℕ) [Fact p.Prime]
    (n : ℕ) (z : Point (E.baseChange Ω)) :
    ∃ y, p ^ n • y = z :=
  weierstrass_divide_over E A t.toAddMonoidHom t.surjective milne p n z

theorem weierstrass_divide_point [DecidableEq Ω] (E : WeierstrassCurve.Affine ℚ)
    (A : AbelianVariety ℚ) (t : A.pointsOver Ω ≃+ Point (E.baseChange Ω))
    (milne : A.MilneFiniteFlat) (p : ℕ) [Fact p.Prime]
    (n : ℕ) (z : E.Point) :
    ∃ y, p ^ n • y = Q484.Height.weierstrassBasePoint E Ω z :=
  weierstrass_divide E A t milne p n _

end Q484.Signed
