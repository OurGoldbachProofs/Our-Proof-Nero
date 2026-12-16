import Q484.Curve.StollSchemeSum
import Q484.Curve.SubgroupCover

import Q484.Rank.FamilyGeometry
import Q484.Geometry.CyclicMultiple
namespace Q484.Curve
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {k : Type} [Field k] [IsAlgClosed k]

private theorem forget_lift (A H S : AbelianVariety k)
    (i : H.variety ⟶ A.variety) (s : S.variety ⟶ A.variety)
    [IsMonHom i] [IsMonHom s] [IsClosedImmersion s.left]
    (incl : subgroupPoints H A i ≤ subgroupPoints S A s) :
    ∃ u : H.variety ⟶ S.variety, IsMonHom u ∧ u ≫ s = i := by
  letI := reduced_smooth_scheme H.variety.hom
  have lift (y : fieldSource k ⟶ H.variety) :
      ∃ x : fieldSource k ⟶ S.variety, x ≫ s = y ≫ i := by
    obtain ⟨x,hx⟩ := incl (show mapPoints H A i (Additive.ofMul y) ∈ subgroupPoints H A i from
      ⟨Additive.ofMul y,rfl⟩)
    exact ⟨x.toMul,congrArg Additive.toMul hx⟩
  obtain ⟨u,hu⟩ := closedLift s i lift
  refine ⟨u,?_,hu⟩
  apply isMonHom_of_additive
  intro T x y
  have cancel {a b : T ⟶ S.variety} (e : a ≫ s = b ≫ s) : a = b :=
    Over.OverMorphism.ext ((cancel_mono s.left).mp
      (congrArg (fun z : T ⟶ A.variety => z.left) e))
  apply cancel
  change ((x.toMul * y.toMul) ≫ u) ≫ s = ((x.toMul ≫ u) * (y.toMul ≫ u)) ≫ s
  rw [Category.assoc,hu,MonObj.mul_comp,MonObj.mul_comp,Category.assoc,Category.assoc,hu]

attribute [local instance] schemePointZariski pointZariski


private theorem forget_closed (U V : AbelianVariety k) (u : U.variety ⟶ V.variety)
    [IsMonHom u] : IsClosed ((mapPoints U V u).range : Set V.points) := by
  have e : ((mapPoints U V u).range : Set V.points) = Set.range (stollCurvePoints U.variety V u) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.toMul,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨Additive.ofMul y,rfl⟩
  rw [e]
  exact stoll_points_closed U.variety V u

theorem stoll_forget {J : Type} [Fintype J] {A : AbelianVariety k} {g : J → A.points}
    (F : FamilyGeometry A g) (a : A.points) (R : FamilyGeometry A (fun j : Option J => j.elim a g))
    (m : ℕ) (P : F.B.points) (hm : 0 < m) (hP : mapPoints F.B F.P F.f P = m • F.point)
    (hd : F.B.cyclicDense P) :
    ∃ (u : R.B.variety ⟶ F.B.variety) (_ : IsMonHom u),
      Function.Surjective (mapPoints R.B F.B u) ∧
      (∀ j, u ≫ F.f ≫ F.π j = R.f ≫ R.π (some j)) ∧
      ∃ (z : R.B.points) (n : ℕ), 0 < n ∧ mapPoints R.B F.B u z = n • P ∧
        mapPoints R.B A (R.f ≫ R.π none) z = n • (m • a) := by
  obtain ⟨n,y,hn,hy,dy⟩ := component_variety_dense R.P R.B R.f R.point R.image
  change mapPoints R.B R.P R.f y = n • R.point at hy
  let z := m • y
  have hcoord (j : Option J) :
      mapPoints R.B A (R.f ≫ R.π j) z = n • (m • j.elim a g) := by
    have hh : mapPoints R.P A (R.π j) R.point = j.elim a g :=
      congrArg Additive.ofMul (R.proj j)
    rw [← hh, ← map_nsmul, ← map_nsmul, smul_comm n m R.point, ← hy, ← map_nsmul]
    exact congrArg Additive.ofMul (Category.assoc z.toMul R.f (R.π j)).symm
  let q : R.B.variety ⟶ F.P.variety := Fan.IsLimit.lift F.limit (fun j => R.f ≫ R.π (some j))
  have eq (j : J) : q ≫ F.π j = R.f ≫ R.π (some j) :=
    Fan.IsLimit.fac F.limit _ j
  have mq : IsMonHom q := by
    apply isMonHom_of_additive
    intro T x y'
    apply Fan.IsLimit.hom_ext F.limit
    intro j
    change ((x.toMul * y'.toMul) ≫ q) ≫ F.π j = ((x.toMul ≫ q) * (y'.toMul ≫ q)) ≫ F.π j
    rw [Category.assoc,eq,MonObj.mul_comp,MonObj.mul_comp,Category.assoc,Category.assoc,eq]
  have ez : mapPoints R.B F.P q z = mapPoints F.B F.P F.f (n • P) := by
    rw [map_nsmul (mapPoints F.B F.P F.f),hP]
    apply Additive.toMul.injective
    apply Fan.IsLimit.hom_ext F.limit
    intro j
    change (z.toMul ≫ q) ≫ F.π j = (n • m • F.point).toMul ≫ F.π j
    rw [Category.assoc,eq]
    have hh : mapPoints F.P A (F.π j) F.point = g j := congrArg Additive.ofMul (F.proj j)
    apply Additive.ofMul.injective
    change mapPoints R.B A (R.f ≫ R.π (some j)) z = mapPoints F.P A (F.π j) (n • m • F.point)
    rw [hcoord,map_nsmul (mapPoints F.P A (F.π j)),map_nsmul (mapPoints F.P A (F.π j)),hh]
    <;> rfl
  have incl : subgroupPoints R.B F.P q ≤ subgroupPoints F.B F.P F.f := by
    rintro _ ⟨w,rfl⟩
    have hc : Continuous (mapPoints R.B F.P q) := pointZariski_continuous _ _ q
    have hs : (AddSubgroup.zmultiples z : Set R.B.points) ⊆
        (mapPoints R.B F.P q) ⁻¹' ((mapPoints F.B F.P F.f).range : Set F.P.points) := by
      intro v hv
      obtain ⟨l,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
      exact ⟨l • (n • P),by rw [map_zsmul,map_zsmul,ez]⟩
    exact closure_minimal hs ((forget_closed _ _ F.f).preimage hc) (R.B.cyclicDense_nsmul dy hm w)
  obtain ⟨u,mu,eu⟩ := forget_lift F.P R.B F.B q F.f incl
  have uz : mapPoints R.B F.B u z = n • P := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    apply (cancel_mono F.f.left).mp
    have e : (z.toMul ≫ u) ≫ F.f = (n • P).toMul ≫ F.f := by
      rw [Category.assoc,eu]
      exact congrArg Additive.toMul ez
    exact congrArg (fun v : fieldSource k ⟶ F.P.variety => v.left) e
  refine ⟨u,mu,?_,fun j => by rw [← Category.assoc,eu,eq],z,n,hn,uz,hcoord none⟩
  intro w
  have hs : (AddSubgroup.zmultiples (n • P) : Set F.B.points) ⊆
      ((mapPoints R.B F.B u).range : Set F.B.points) := by
    intro v hv
    obtain ⟨l,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
    exact ⟨l • z,by rw [map_zsmul,uz]⟩
  exact closure_minimal hs (forget_closed _ _ u) (F.B.cyclicDense_nsmul hd hn w)

end Q484.Curve



