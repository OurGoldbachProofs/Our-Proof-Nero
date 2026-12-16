import Q484.Geometry.Universal

namespace Q484.JointCrystal
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

noncomputable def curveBoxGermKernel (_h : E.degree = 1) : K →+ E.points :=
  (E.kernel (fieldSource K)).comp
    { toFun := fun t _ => (Scheme.ΓSpecIso (.of K)).inv t
      map_zero' := funext fun _ => map_zero (Scheme.ΓSpecIso (.of K)).inv.hom
      map_add' := fun t s => funext fun _ => map_add (Scheme.ΓSpecIso (.of K)).inv.hom t s }

theorem curveBoxGermKernel_injective (h : E.degree = 1) :
    Function.Injective (curveBoxGermKernel E h) := by
  intro t s e
  let i : Fin E.degree := ⟨0,by omega⟩
  have eq : (Scheme.ΓSpecIso (.of K)).inv t = (Scheme.ΓSpecIso (.of K)).inv s :=
    congrFun (E.faithful (fieldSource K) e) i
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id t).symm.trans
    ((congrArg (fun a => (Scheme.ΓSpecIso (.of K)).hom a) eq).trans
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id s))

theorem curveBoxGermKernel_exact (h : E.degree = 1) (x : E.points) :
    E.project (fieldSource K) x = 0 ↔ ∃ t, curveBoxGermKernel E h t = x := by
  refine (E.exactness (fieldSource K) x).trans ?_
  constructor
  · rintro ⟨v,rfl⟩
    let i : Fin E.degree := ⟨0,by omega⟩
    refine ⟨(Scheme.ΓSpecIso (.of K)).hom (v i),?_⟩
    apply congrArg (E.kernel (fieldSource K))
    funext j
    have e : i = j := Fin.ext (by omega)
    subst j
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).hom_inv_id (v i)
  · rintro ⟨t,rfl⟩
    exact ⟨fun _ => (Scheme.ΓSpecIso (.of K)).inv t,rfl⟩

end Q484.JointCrystal

