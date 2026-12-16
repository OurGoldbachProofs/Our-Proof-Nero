import Q484.Geometry.Statement

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.AbelianVariety

variable {K : Type} [Field K] (A : AbelianVariety K)

theorem cyclicDense_iff_of_support_dense
    (hd : DenseRange (pointSupport A.variety)) (P : A.points) :
    A.cyclicDense P ↔
      DenseRange (fun n : ℤ => pointSupport A.variety (n • P).toMul) := by
  let : TopologicalSpace A.points := schemePointZariski A.variety
  let f : A.points → A.variety.left := fun x => pointSupport A.variety x.toMul
  have hind : Topology.IsInducing f := ⟨rfl⟩
  change Dense (AddSubgroup.zmultiples P : Set A.points) ↔
    Dense (Set.range (fun n : ℤ => f (n • P)))
  constructor
  · intro h
    apply dense_iff_inter_open.mpr
    intro U hu hU
    obtain ⟨_,hx,x,rfl⟩ := dense_iff_inter_open.mp hd U hu hU
    obtain ⟨y,hy,hz⟩ := dense_iff_inter_open.mp h (f ⁻¹' U)
      (hu.preimage hind.continuous) ⟨Additive.ofMul x,hx⟩
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    exact ⟨_,hy,n,rfl⟩
  · intro h
    apply dense_iff_inter_open.mpr
    intro U hu hU
    obtain ⟨V,hv,rfl⟩ := hind.isOpen_iff.mp hu
    obtain ⟨x,hx⟩ := hU
    obtain ⟨_,hy,n,rfl⟩ := dense_iff_inter_open.mp h V hv ⟨f x,hx⟩
    exact ⟨n • P,hy,AddSubgroup.mem_zmultiples_iff.mpr ⟨n,rfl⟩⟩

theorem cyclicDense_of_denseRange (P : A.points)
    (h : DenseRange (fun n : ℤ => pointSupport A.variety (n • P).toMul)) :
    A.cyclicDense P := by
  have hd : DenseRange (pointSupport A.variety) := by
    intro y
    refine closure_mono ?_ (h y)
    rintro _ ⟨n,rfl⟩
    exact ⟨(n • P).toMul,rfl⟩
  exact (A.cyclicDense_iff_of_support_dense hd P).mpr h

end Q484.Geometry.AbelianVariety


