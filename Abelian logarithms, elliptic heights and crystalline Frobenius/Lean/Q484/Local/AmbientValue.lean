import Q484.Geometry.BaseTopology
import Q484.Geometry.AmbientCoord
import Q484.TangentBase.Chart

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.TangentBase
open scoped CategoryTheory.MonObj

namespace Q484.Local

variable {K : Type} [Field K] (L : Type) [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {ρ : Type} [Fintype ρ]
    (C : E.parameters ρ)

theorem ambient_value (x : fieldSource L ⟶ ambientBase E.total L)
    (hx : pointSupport (ambientBase E.total L) x ∈ (baseChart L C).U) :
    E.ambientCoord C ((ambientAddEquiv E.total L).symm (Additive.ofMul x)) =
      (baseChart L C).evalK x hx := by
  obtain ⟨y, rfl⟩ := (ambientPointEquiv E.total L).surjective x
  change E.ambientCoord C ((ambientAddEquiv E.total L).symm
    (ambientAddEquiv E.total L (Additive.ofMul y))) =
    (baseChart L C).evalK (ambientBasePoint y) hx
  have hy := (baseChart_mem L C y).mp hx
  rw [AddEquiv.symm_apply_apply]
  unfold VectorExtension.ambientCoord
  split
  · exact funext fun i => (baseChart_eval L C y hy hx i).symm
  · rename_i h
    exact (h hy).elim

theorem baseOrigin_one : baseOrigin L E.origin = 1 := by
  have h : fieldPointArrow K L ≫ E.origin = 1 :=
    MonObj.comp_one (M := E.total) (fieldPointArrow K L)
  unfold baseOrigin
  rw [h]
  exact congrArg Additive.toMul (map_zero (ambientAddEquiv E.total L))

end Q484.Local
