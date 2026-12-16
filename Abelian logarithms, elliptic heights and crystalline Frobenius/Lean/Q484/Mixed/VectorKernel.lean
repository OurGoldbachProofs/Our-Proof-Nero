import Q484.Geometry.Universal
import Q484.Readout.Lift

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Mixed
open Q484.Geometry

variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero L]
    {A : AbelianVariety K}

/-- On a geometric fibre of the projection, multiplication by any
nonzero natural number separates lifts in characteristic zero. -/
theorem vector_project_injective (E : VectorExtension A) {N : ℕ} (hN : N ≠ 0)
    {x y : schemePoints E.total (Over.mk (fieldSpecMap K L))}
    (hm : N • x = N • y)
    (hp : E.project (Over.mk (fieldSpecMap K L)) x =
      E.project (Over.mk (fieldSpecMap K L)) y) :
    x = y := by
  let T := Over.mk (fieldSpecMap K L)
  have h : x - y ∈ (E.kernel T).range := by
    rw [← E.project_kernel, AddMonoidHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr hp
  obtain ⟨v, hv⟩ := h
  have hz : N • v = 0 := by
    apply E.faithful T
    rw [map_nsmul, hv, smul_sub, hm, sub_self, map_zero]
  have hv0 : v = 0 := by
    funext i
    let e := Scheme.ΓSpecIso (.of L)
    have hi : N • v i = 0 := congrFun hz i
    have he : N • (e.hom.hom (v i) : L) = 0 := by
      rw [← map_nsmul, hi, map_zero]
    rw [nsmul_eq_mul] at he
    have h0 : e.hom.hom (v i) = 0 :=
      (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hN)
    calc
      v i = e.inv.hom (e.hom.hom (v i)) :=
        (ConcreteCategory.congr_hom e.hom_inv_id (v i)).symm
      _ = 0 := by rw [h0, map_zero]
  exact sub_eq_zero.mp (hv.symm.trans (by rw [hv0, map_zero]))

end Q484.Mixed
