import Q484.Geometry.AmbientKernel

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.AddSection
open Q484.Geometry
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
    (E : VectorExtension A)

theorem ambientKernel_injective : Function.Injective (E.ambientKernel L) := by
  intro x y h
  have hv : (fun i => (Scheme.ΓSpecIso (.of L)).inv (x i)) =
      (fun i => (Scheme.ΓSpecIso (.of L)).inv (y i)) :=
    E.faithful (Over.mk (fieldSpecMap K L)) h
  funext i
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).inv_hom_id (x i)).symm.trans
    ((congrArg (Scheme.ΓSpecIso (.of L)).hom.hom (congrFun hv i)).trans
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).inv_hom_id (y i)))

open scoped Classical in
def vectorAt (a b : E.ambientPoints L) : Fin E.degree → L :=
  if h : ∃ v, E.ambientKernel L v = a - b then h.choose else 0

theorem vectorAt_unique (a b : E.ambientPoints L) (v : Fin E.degree → L)
    (hv : E.ambientKernel L v = a - b) : vectorAt E a b = v := by
  have h : ∃ w, E.ambientKernel L w = a - b := ⟨v, hv⟩
  unfold vectorAt
  rw [dif_pos h]
  exact ambientKernel_injective E (h.choose_spec.trans hv.symm)

theorem vectorAt_spec (a b : E.ambientPoints L)
    (h : E.project _ a = E.project _ b) : E.ambientKernel L (vectorAt E a b) = a - b := by
  have hm : a - b ∈ (E.project (Over.mk (fieldSpecMap K L))).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, h, sub_self]
  obtain ⟨v, hv⟩ := E.project_ker_le_ambientKernel L hm
  rw [vectorAt_unique E a b v hv, hv]

theorem vectorAt_self (a : E.ambientPoints L) : vectorAt E a a = 0 :=
  vectorAt_unique E a a 0 (by rw [map_zero, sub_self])

theorem vectorAt_add (a b x y z : E.ambientPoints L)
    (ha : E.project _ a = E.project _ x) (hb : E.project _ b = E.project _ y)
    (v : Fin E.degree → L) (hv : x + y - z = E.ambientKernel L v) :
    vectorAt E (a + b) z = vectorAt E a x + vectorAt E b y + v := by
  apply vectorAt_unique
  rw [map_add, map_add, vectorAt_spec E a x ha, vectorAt_spec E b y hb, ← hv]
  abel

end
end Q484.AddSection
