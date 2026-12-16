import Q484.Readout.DenseValues
import Q484.Readout.CDSeparated
import Q484.Readout.CDEndos
import Q484.Readout.CDInclude
import Q484.Geometry.AbelianTopology

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Mixed

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem cd_dense_values (A : AbelianVariety K)
    (R : A.points)
    (hd : DenseRange (fun n : ℤ => pointSupport A.variety (n • R).toMul))
    (f : productPoints A Unit Ω →+ productPoints A Unit Ω)
    (hf : f ∈ cdEndos A Ω) (hR : f (A.extend Ω R, 0) = 0) :
    ∀ a : A.pointsOver Ω, f (a, 0) = 0 := by
  have : IsSeparated (productScheme A Unit).hom := productScheme_isSeparated A
  obtain ⟨φ, hφ⟩ := hf
  have he (a : A.pointsOver Ω) :
      a.toMul ≫ cdInclude A ≫ φ = a.toMul ≫ A.multiplication 0 ≫ cdInclude A ↔
        f (a, 0) = 0 := by
    rw [← Category.assoc, cdInclude_points, ← hφ,
      ← Category.assoc, A.multiplication_apply, zero_smul, cdInclude_points]
    exact (productSchemePoints A Unit Ω).injective.eq_iff
  have hh (a : A.pointsOver Ω) : a.toMul ≫ cdInclude A ≫ φ = a.toMul ≫ A.multiplication 0 ≫ cdInclude A := by
    apply denseValues_ext _ _ (fun n => (n • R).toMul) hd _ a.toMul
    intro n
    have hm : f (A.extend Ω (n • R), 0) = 0 := by
      rw [map_zsmul, show (n • A.extend Ω R, (0 : Additive (Unit → Ωˣ))) =
        n • ((A.extend Ω R, 0) : productPoints A Unit Ω) from Prod.ext rfl (smul_zero n).symm,
        map_zsmul, hR, smul_zero]
    have ht := (he _).mpr hm
    apply Over.OverMorphism.ext
    haveI : Epi (fieldPointArrow K Ω).left := fieldSpecMap_epi K Ω
    apply (cancel_epi (fieldPointArrow K Ω).left).mp
    change (fieldPointArrow K Ω ≫ (n • R).toMul ≫ cdInclude A ≫ φ).left =
      (fieldPointArrow K Ω ≫ (n • R).toMul ≫ A.multiplication 0 ≫ cdInclude A).left
    rw [← Category.assoc, ← Category.assoc (fieldPointArrow K Ω) (n • R).toMul
      (A.multiplication 0 ≫ cdInclude A)]
    exact congrArg (fun g : algebraSpec K Ω ⟶ productScheme A Unit => g.left) ht
  intro a
  exact (he a).mp (hh a)

end Q484.Readout

