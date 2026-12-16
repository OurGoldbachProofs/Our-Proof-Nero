import Q484.Projection.TotalOrbit
import Q484.Geometry.AffineEval
import Q484.Readout.SectionDerivation

open CategoryTheory AlgebraicGeometry Q484.Readout
open scoped CategoryTheory.MonObj
namespace Q484.Geometry

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {ρ : Type} [Fintype ρ]

theorem receiving_multiple (P : E.points)
    (hd : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) P).toMul))
    (V : A.variety.left.Opens) (hne : Nonempty V) :
    ∃ n : ℤ, pointSupport E.total (n • P).toMul ∈ E.projection.left ⁻¹ᵁ V := by
  obtain ⟨x⟩ := hne
  obtain ⟨n, hn⟩ := hd.exists_mem_open V.isOpen ⟨x.val, x.property⟩
  refine ⟨n, ?_⟩
  change pointSupport A.variety (E.project (fieldSource K) (n • P)).toMul ∈ V
  rw [map_zsmul]
  exact hn

theorem receiving_multiple_preimage (P : E.points)
    (hd : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) P).toMul))
    (V : A.variety.left.Opens) (hne : Nonempty (E.projection.left ⁻¹ᵁ V)) :
    ∃ n : ℤ, pointSupport E.total (n • P).toMul ∈ E.projection.left ⁻¹ᵁ V := by
  obtain ⟨x⟩ := hne
  exact receiving_multiple E P hd V ⟨⟨E.projection.left x.val, x.property⟩⟩

variable (Z : E.total.left.Opens) (Y : ρ → Γ(E.total.left,Z))
    {x : fieldSource K ⟶ E.total} (hx : pointSupport E.total x ∈ Z)

noncomputable abbrev receivingRegular : RegularChart E.total x ρ :=
  ⟨Z, hx, Y⟩

theorem receivingRegular_algebra :
    (sectionConstants (receivingRegular E Z Y hx)).toAlgebra =
      sectionAlgebra (A := E.total) Z := rfl

attribute [local instance] sectionAlgebra

theorem receivingRegular_gen
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) Y)) :
    let C := receivingRegular E Z Y hx
    letI := (sectionConstants C).toAlgebra
    ∀ s : Γ(E.total.left,C.U), ∃ p : MvPolynomial ρ K, MvPolynomial.aeval C.coord p = s :=
  gen

end Q484.Geometry
