import Q484.Curve.StollSchemeMaximal
import Q484.Rank.AbelianSubgroup
import Q484.Geometry.PointsConnected

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem stoll_sum_connected {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (tr : ∀ a : G, Continuous (fun b : G => a + b))
    (H J : AddSubgroup G) (h : IsPreconnected (H : Set G))
    (j : IsPreconnected (J : Set G)) : IsConnected ((H ⊔ J : AddSubgroup G) : Set G) := by
  refine ⟨⟨0, (H ⊔ J : AddSubgroup G).zero_mem⟩, ?_⟩
  intro U V hu hv cover
  rintro ⟨x,hx,hxu⟩ ⟨y,hy,hyv⟩
  have slice (z : G) (hz : z ∈ (H ⊔ J : AddSubgroup G)) :
      ∃ S : Set G, IsPreconnected S ∧ z ∈ S ∧ S ⊆ ↑(H ⊔ J : AddSubgroup G) ∧
        ((H : Set G) ∩ S).Nonempty := by
    obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hz
    refine ⟨(fun t => a + t) '' (J : Set G), j.image _ (tr a).continuousOn,
      ⟨b,hb,rfl⟩,?_,a,ha,0,J.zero_mem,add_zero a⟩
    rintro _ ⟨t,ht,rfl⟩
    exact AddSubgroup.mem_sup.mpr ⟨a,ha,t,ht,rfl⟩
  obtain ⟨S,hs,xs,ss,os⟩ := slice x hx
  obtain ⟨T,ht,yt,st,ot⟩ := slice y hy
  obtain ⟨t,th,tt⟩ := ot
  obtain ⟨s,sh,ssx⟩ := os
  have join := IsPreconnected.union t (Or.inl th : t ∈ (H : Set G) ∪ S) tt
    (IsPreconnected.union s sh ssx h hs) ht
  have sub : ((H : Set G) ∪ S) ∪ T ⊆ ↑(H ⊔ J : AddSubgroup G) :=
    Set.union_subset (Set.union_subset (show H ≤ H ⊔ J from le_sup_left) ss) st
  obtain ⟨z,hz,huv⟩ := join U V hu hv (sub.trans cover)
    ⟨x,Or.inl (Or.inr xs),hxu⟩ ⟨y,Or.inr yt,hyv⟩
  exact ⟨z,sub hz,huv⟩

variable {k : Type} [Field k] [IsAlgClosed k]

theorem stoll_scheme_sum (A H J : AbelianVariety k)
    (i : H.variety ⟶ A.variety) (j : J.variety ⟶ A.variety) [IsMonHom i] [IsMonHom j] :
    ∃ (S : AbelianVariety k) (s : S.variety ⟶ A.variety) (_ : IsMonHom s),
      IsClosedImmersion s.left ∧ subgroupPoints S A s = subgroupPoints H A i ⊔ subgroupPoints J A j := by
  let P := H.variety ⊗ J.variety
  have : IsProper P.hom := by
    change IsProper (Limits.pullback.fst H.variety.hom J.variety.hom ≫ H.variety.hom)
    infer_instance
  let f : P ⟶ A.variety := (fst _ _ ≫ i) * (snd _ _ ≫ j)
  have eq : (↑(subgroupPoints H A i ⊔ subgroupPoints J A j : AddSubgroup A.points) : Set A.points) =
      Set.range (stollCurvePoints P A f) := by
    ext z
    constructor
    · intro hz
      obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp hz
      refine ⟨lift x.toMul y.toMul,?_⟩
      apply Additive.toMul.injective
      change lift x.toMul y.toMul ≫ f = (x.toMul ≫ i) * (y.toMul ≫ j)
      unfold f
      rw [MonObj.comp_mul,← Category.assoc,← Category.assoc,lift_fst,lift_snd]
    · rintro ⟨x,rfl⟩
      refine AddSubgroup.mem_sup.mpr ⟨_,⟨Additive.ofMul (x ≫ fst _ _),rfl⟩,
        _,⟨Additive.ofMul (x ≫ snd _ _),rfl⟩,?_⟩
      apply Additive.toMul.injective
      change ((x ≫ fst _ _) ≫ i) * ((x ≫ snd _ _) ≫ j) = x ≫ f
      unfold f
      rw [MonObj.comp_mul,Category.assoc,Category.assoc]
  have cl := stoll_points_closed P A f
  rw [← eq] at cl
  letI := H.points_connected
  letI := J.points_connected
  have con := stoll_sum_connected (pointTranslation_continuous A.variety)
    (subgroupPoints H A i) (subgroupPoints J A j)
    (isPreconnected_range (show Continuous (mapPoints H A i) from
      pointZariski_continuous H.variety A.variety i))
    (isPreconnected_range (show Continuous (mapPoints J A j) from
      pointZariski_continuous J.variety A.variety j))
  obtain ⟨S,s,mon,closed,im⟩ := abelian_subgroup A _ cl con
  exact ⟨S,s,mon,closed,im⟩

end Q484.Curve

