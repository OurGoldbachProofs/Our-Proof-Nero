import Q484.JointCrystal.CurveBoxGermCompare
import Q484.JointCrystal.CurveBoxGermKernel
import Q484.Geometry.Lift

namespace Q484.JointCrystal
open Q484.Crystal Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000

theorem curveBoxGermGeometric {K : Type} [Field K] [CharZero K] [DecidableEq K]
    [IsAlgClosed K] (W : WeierstrassCurve.Affine K) [Infinite W.Point]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {A : AbelianVariety K} (E : VectorExtension A) (h : E.degree = 1)
    (eA : A.points ≃+ W.Point) (c : E.points → K) :
    let ρ := eA.toAddMonoidHom.comp (E.project (fieldSource K))
    let inclK := curveBoxGermKernel E h
    (∀ x t, ρ x ≠ 0 → c (x+inclK t) = c x+t) →
    (∀ x y, ρ x ≠ 0 → ρ y ≠ 0 →
      affineCoords W (ρ x) false ≠ affineCoords W (ρ y) false →
      c (x+y) = c x+c y-curveBoxSlope W (ρ x) (ρ y)) →
    ∃ (G : Type) (_ : AddCommGroup G) (π : G →+ W.Point) (κ : K →+ G) (b : G → K),
      Function.Injective κ ∧ Function.Surjective π ∧ (∀ x, π x = 0 ↔ ∃ t, κ t = x) ∧
      Function.Bijective (fun x => (π x,b x)) ∧
      (∀ x t, b (x+κ t) = b x+t) ∧
      (∀ x y, π x ≠ 0 → π y ≠ 0 → affineCoords W (π x) false ≠ affineCoords W (π y) false →
        b (x+y) = b x + b y - curveBoxSlope W (π x) (π y)) ∧
      ∃! e : G ≃+ E.points, (∀ x, ρ (e x) = π x) ∧ (∀ t, e (κ t) = inclK t) ∧
        (∀ x r, π (x+r) ≠ 0 → c (e x+e r) = b (x+r)) := by
  intro ρ inclK vertical law
  have sur : Function.Surjective ρ :=
    eA.surjective.comp (E.project_surjective (L := K) (𝟙 (Spec (.of K))))
  have ker (x : E.points) : ρ x = 0 ↔ ∃ t, inclK t = x := by
    change eA (E.project (fieldSource K) x) = 0 ↔ _
    rw [map_eq_zero_iff eA eA.injective]
    exact curveBoxGermKernel_exact E h x
  exact curveBoxGermCompare W h₁ h₂ h₃ ρ inclK c (curveBoxGermKernel_injective E h)
    sur ker vertical law

end Q484.JointCrystal



