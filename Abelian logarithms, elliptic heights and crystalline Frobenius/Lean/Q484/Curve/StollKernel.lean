import Q484.Rank.BaseReduced
import Q484.Curve.HighQuotient
import Q484.Rank.LieDimension
import Q484.Geometry.ClosedPoint

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
variable {k : Type} [Field k] (H A Y : AbelianVariety k)
    (i : H.variety ⟶ A.variety) [IsMonHom i]
    (π : A.variety ⟶ Y.variety) [IsMonHom π]

theorem stoll_kernel_points
    (pb : IsPullback i.left H.variety.hom π.left Y.origin.left) :
    (mapPoints A Y π).ker = (mapPoints H A i).range := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hx
    have eq : x.toMul.left ≫ π.left = 𝟙 (Spec (.of k)) ≫ Y.origin.left := by
      rw [Category.id_comp]
      exact congrArg (fun y : Y.points => y.toMul.left) hx
    refine ⟨Additive.ofMul (Over.homMk (pb.lift _ _ eq) (pb.lift_snd _ _ eq)),?_⟩
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    exact pb.lift_fst _ _ eq
  · rintro ⟨y,rfl⟩
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change (y.toMul.left ≫ i.left) ≫ π.left = Y.origin.left
    rw [Category.assoc,pb.w,← Category.assoc,Over.w y.toMul]
    exact Category.id_comp _

set_option maxHeartbeats 1200000 in
theorem stoll_kernel_lie [IsAlgClosed k]
    {n : ℕ} (C : A.parameters (Fin n)) (good : A.goodParameters C)
    (sub : (mapPoints H A i).range ≤ (mapPoints A Y π).ker) :
    LinearMap.range (chartDerivative (C.pull i (MonObj.one_comp (X := fieldSource k) i))) ≤
      LinearMap.ker ((factorDifferential Y A π).comp (lieParameterEquiv A C good).symm.toLinearMap) := by
  letI := reduced_smooth_scheme H.variety.hom
  have hbase : (i.left ≫ π.left) ≫ Y.variety.hom = H.variety.hom := by
    rw [Category.assoc,Over.w π,Over.w i]
  have : LocallyOfFiniteType ((i.left ≫ π.left) ≫ Y.variety.hom) := by
    rw [hbase]
    infer_instance
  have eq : i.left ≫ π.left = H.variety.hom ≫ Y.origin.left := by
    apply ext_of_apply_eq Y.variety.hom Set.univ isOpen_univ.isLocallyClosed dense_univ
    · intro x _ hx
      obtain ⟨y,rfl⟩ := exists_point_of_closed H.variety x hx
      have he := AddMonoidHom.mem_ker.mp (sub (show mapPoints H A i (Additive.ofMul y) ∈
          (mapPoints H A i).range from ⟨_,rfl⟩))
      have hh : y.left ≫ i.left ≫ π.left = y.left ≫ H.variety.hom ≫ Y.origin.left := by
        rw [← Category.assoc,← Category.assoc y.left H.variety.hom,Over.w y]
        change _ = 𝟙 (Spec (.of k)) ≫ Y.origin.left
        rw [Category.id_comp]
        exact congrArg (fun z : Y.points => z.toMul.left) he
      exact congrArg (fun g : Spec (.of k) ⟶ Y.variety.left => g (⊥ : PrimeSpectrum k)) hh
    · rw [hbase,Category.assoc,Over.w Y.origin]
      exact (Category.comp_id _).symm
  rintro _ ⟨v,rfl⟩
  obtain ⟨w,hw,hc⟩ := mono_push H A i C v
  rw [LinearMap.mem_ker,← hc]
  change factorDifferential Y A π ((lieParameterEquiv A C good).symm
    (lieParameterEquiv A C good w)) = 0
  rw [LinearEquiv.symm_apply_apply]
  apply tangentPoint_injective
  have hp : tangentPoint (factorDifferential Y A π w) = tangentPoint w ≫ π.left :=
    (TraceTangent.projected_exists Y.variety A.variety Y.origin A.origin π
      (MonObj.one_comp (X := fieldSource k) π) w).choose_spec
  rw [hp,hw,Category.assoc,eq,← Category.assoc,tangentPoint_base,tangentPoint_zero_vector]

end
end Q484.Curve


