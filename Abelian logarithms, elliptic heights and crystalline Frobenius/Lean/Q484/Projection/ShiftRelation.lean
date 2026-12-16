import Q484.Projection.ShiftCertificate
import Q484.Projection.ShiftRename

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddChange MvPolynomial
open scoped CategoryTheory.MonObj
namespace Q484.Projection
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
variable {I T K : Type} [Field K] [Fintype I] [Fintype T] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space I K) (i : I)
    {D : Over (Spec (.of K))} (j : D ⟶ A.variety) (k l : T → I)


def ShiftRelation (G : Ideal (MvPolynomial ((T ⊕ T) × I) K)) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] (w : (T ⊕ T) × I → F),
    (∀ p ∈ G, aeval w p = 0) ↔
      ∃ (t : T → A.pointsOver F) (x : A.pointsOver F)
        (ht : ∀ r, (t r).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (l r))
        (hy : ∀ r, (t r + x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (k r)),
        let z := fun p : T × I => pivotRatios e (l p.1) (t p.1) (ht p.1) p.2
        let y := fun p : T × I => pivotRatios e (k p.1) (t p.1 + x) (hy p.1) p.2
        w = (Sum.elim y z) ∘ shiftSplit

def ShiftParameterTest {m : ℕ} (H : Fin m → MvPolynomial (T × I) K) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] (t : T → A.pointsOver F)
    (ht : ∀ r, (t r).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (l r)),
    (Pi.lift (fun r => (t r).toMul)).left (⊥ : PrimeSpectrum F) ∈
      closure (Set.range (incidenceMap T j).left) ↔
        ∀ b, aeval (fun p : T × I => pivotRatios e (l p.1) (t p.1) (ht p.1) p.2) (H b) = 0

end Q484.Projection
