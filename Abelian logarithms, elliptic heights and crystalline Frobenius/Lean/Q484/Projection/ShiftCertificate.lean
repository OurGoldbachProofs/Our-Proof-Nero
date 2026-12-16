import Q484.Local.RelativeIncidence
import Q484.Local.ProjectiveDivisor
import Q484.AddChange.Pivot

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddChange MvPolynomial
open scoped CategoryTheory.MonObj
namespace Q484.Projection
variable {I T K : Type} [Field K] [Fintype I] [Fintype T] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space I K) (i : I)
    {D : Over (Spec (.of K))} (j : D ⟶ A.variety) (k l : T → I)

def ShiftCertificate : Prop :=
  ∃ (m : ℕ) (H : Fin m → MvPolynomial (T × I) K)
    (a : Fin m → T → MvPolynomial ((T × I) ⊕ (T × I)) K),
    ∀ (F : Type) [Field F] [Algebra K F] (t : T → A.pointsOver F)
      (ht : ∀ r, (t r).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (l r)),
      (Pi.lift (fun r => (t r).toMul)).left (⊥ : PrimeSpectrum F) ∉
        closure (Set.range (incidenceMap T j).left) →
      let z := fun p : T × I => pivotRatios e (l p.1) (t p.1) (ht p.1) p.2
      ∃ b, aeval z (H b) ≠ 0 ∧
        ∀ (x : A.pointsOver F)
          (hy : ∀ r, (t r + x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (k r)),
          let y := fun p : T × I => pivotRatios e (k p.1) (t p.1 + x) (hy p.1) p.2
          aeval z (H b) = ∑ r, aeval (Sum.elim y z) (a b r) * y (r,i)

end Q484.Projection
