import Q484.Curve.GenericAffinePoint
import Q484.Curve.DiagonalUniformOpen
import Q484.Curve.MapThreshold
import Q484.Curve.StollAffineFraction
import Q484.Curve.TensorNoetherian
import Q484.Curve.DerivationAlgebraic
import Q484.Curve.CurveOpenDimension
import Q484.Geometry.ProjectivePole
import Q484.AddFibre.FromSpec

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open scoped TensorProduct CategoryTheory.MonObj
attribute [local instance] sectionAlgebra Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

private theorem stollRestrictPair {X Y Z B : Scheme.{0}} (p q : Z ⟶ X) (d : X ⟶ Z)
    (f : X ⟶ B) (sq : IsPullback p q f f) (dp : d ≫ p = 𝟙 _) (dq : d ≫ q = 𝟙 _)
    (j : Y ⟶ X) [IsOpenImmersion j] :
    ∃ (T : Scheme.{0}) (i : T ⟶ Z) (_ : IsOpenImmersion i) (u v : T ⟶ Y) (l : Y ⟶ T),
      IsPullback u v (j ≫ f) (j ≫ f) ∧ l ≫ u = 𝟙 _ ∧ l ≫ v = 𝟙 _ ∧
      i ≫ p = u ≫ j ∧ i ≫ q = v ≫ j ∧ l ≫ i = j ≫ d := by
  let a := pullback.fst p j
  let b := pullback.snd p j
  have h : IsPullback a b p j := IsPullback.of_hasPullback _ _
  have h' : IsPullback b (a ≫ q) (j ≫ f) f := h.flip.paste_vert sq
  let c := pullback.fst (a ≫ q) j
  let e := pullback.snd (a ≫ q) j
  have g : IsPullback c e (a ≫ q) j := IsPullback.of_hasPullback _ _
  have g' : IsPullback (c ≫ b) e (j ≫ f) (j ≫ f) := g.paste_horiz h'
  have ha : (j ≫ d) ≫ p = 𝟙 Y ≫ j := by rw [Category.assoc,dp,Category.comp_id,Category.id_comp]
  let s := h.lift _ _ ha
  have hb : s ≫ a ≫ q = 𝟙 Y ≫ j := by
    rw [← Category.assoc,show s ≫ a = j ≫ d from h.lift_fst _ _ _,Category.assoc,dq,
      Category.comp_id,Category.id_comp]
  let l := g.lift _ _ hb
  have hc : l ≫ c = s := g.lift_fst _ _ _
  have ho : IsOpenImmersion (c ≫ a) := by unfold c a; infer_instance
  exact ⟨_,c ≫ a,ho,_,_,l,g',by rw [← Category.assoc,hc]; exact h.lift_snd _ _ _,
    g.lift_snd _ _ _,by rw [Category.assoc,h.w,Category.assoc],
    (Category.assoc _ _ _).trans g.w,by rw [← Category.assoc,hc]; exact h.lift_fst _ _ _⟩

private theorem stollAppSquare {X Y Z T : Scheme.{0}} (i : T ⟶ Z) [IsOpenImmersion i]
    (j : Y ⟶ X) (p : Z ⟶ X) (u : T ⟶ Y) (ep : i ≫ p = u ≫ j)
    (U : X.Opens) (V : Y.Opens) (W : T.Opens)
    (hj : V ≤ j ⁻¹ᵁ U) (hu : W ≤ u ⁻¹ᵁ V) (hp : i ''ᵁ W ≤ p ⁻¹ᵁ U)
    (t : Γ(X,U)) :
    (i.appIso W).hom (p.appLE U (i ''ᵁ W) hp t) = u.appLE V W hu (j.appLE U V hj t) := by
  rw [i.appIso_hom' W]
  have eq : p.appLE U (i ''ᵁ W) hp ≫ i.appLE (i ''ᵁ W) W (i.preimage_image_eq W).ge =
      j.appLE U V hj ≫ u.appLE V W hu := by
    rw [Scheme.Hom.appLE_comp_appLE,Scheme.Hom.appLE_comp_appLE]
    have tr (a b : T ⟶ X) (e : a = b) (ha : W ≤ a ⁻¹ᵁ U) (hb : W ≤ b ⁻¹ᵁ U) :
        a.appLE U W ha = b.appLE U W hb := by subst b; rfl
    exact tr _ _ ep _ _
  exact ConcreteCategory.congr_hom eq t

private theorem stollAppRestrict {X : Scheme.{0}} (U : X.Opens) (hU : IsAffineOpen U)
    (V : (Spec Γ(X,U)).Opens) (L : X.Opens) (hL : L ≤ U) (hj : V ≤ hU.fromSpec ⁻¹ᵁ L)
    (t : Γ(X,U)) :
    hU.fromSpec.appLE L V hj (X.presheaf.map (homOfLE hL).op t) = affineConst V t := by
  have htop : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
  have eq : X.presheaf.map (homOfLE hL).op ≫ hU.fromSpec.appLE L V hj =
      (Scheme.ΓSpecIso Γ(X,U)).inv ≫ Scheme.Hom.appLE (𝟙 (Spec Γ(X,U))) ⊤ V (by simp) := by
    rw [← Q484.AddFibre.fromSpec_appLE_self hU htop]
    have hres : X.presheaf.map (homOfLE hL).op = (𝟙 X : X ⟶ X).appLE U L hL := by
      simp [Scheme.Hom.appLE]
    rw [hres,Scheme.Hom.appLE_comp_appLE,Scheme.Hom.appLE_comp_appLE]
    have tr (a b : Spec Γ(X,U) ⟶ X) (e : a = b) (ha : V ≤ a ⁻¹ᵁ U) (hb : V ≤ b ⁻¹ᵁ U) :
        a.appLE U V ha = b.appLE U V hb := by subst b; rfl
    exact tr _ _ (by simp) _ _
  exact ConcreteCategory.congr_hom eq t

private theorem stollKernelTransfer {X Y Z T : Scheme.{0}}
    (i : T ⟶ Z) [IsOpenImmersion i] (j : Y ⟶ X) [IsOpenImmersion j]
    (p q : Z ⟶ X) (u v : T ⟶ Y) (Δ : X ⟶ Z) (l : Y ⟶ T)
    (ep : i ≫ p = u ≫ j) (eq : i ≫ q = v ≫ j) (el : l ≫ i = j ≫ Δ)
    (V : Y.Opens) (W : T.Opens)
    (hu : W ≤ u ⁻¹ᵁ V) (hv : W ≤ v ⁻¹ᵁ V) (hl : V ≤ l ⁻¹ᵁ W)
    (t : Γ(X,j ''ᵁ V)) (a : Γ(Y,V))
    (ha : j.appLE (j ''ᵁ V) V (j.preimage_image_eq V).ge t = a)
    (hk : RingHom.ker (l.appLE W V hl).hom ≤
      Ideal.span {u.appLE V W hu a - v.appLE V W hv a}) :
    ∃ (hp : i ''ᵁ W ≤ p ⁻¹ᵁ (j ''ᵁ V)) (hq : i ''ᵁ W ≤ q ⁻¹ᵁ (j ''ᵁ V))
      (hd : j ''ᵁ V ≤ Δ ⁻¹ᵁ (i ''ᵁ W)),
      RingHom.ker (Δ.appLE (i ''ᵁ W) (j ''ᵁ V) hd).hom ≤
      Ideal.span {p.appLE _ _ hp t - q.appLE _ _ hq t} := by
  have hp : i ''ᵁ W ≤ p ⁻¹ᵁ (j ''ᵁ V) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨u z,hu hz,congrArg (fun g : T ⟶ X => g z) ep.symm⟩
  have hq : i ''ᵁ W ≤ q ⁻¹ᵁ (j ''ᵁ V) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨v z,hv hz,congrArg (fun g : T ⟶ X => g z) eq.symm⟩
  have hd : j ''ᵁ V ≤ Δ ⁻¹ᵁ (i ''ᵁ W) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨l z,hl hz,congrArg (fun g : Y ⟶ Z => g z) el⟩
  refine ⟨hp,hq,hd,?_⟩
  intro b hb
  have hz : (i.appIso W).hom b ∈ RingHom.ker (l.appLE W V hl).hom := by
    have e := stollAppSquare j i Δ l el.symm (i ''ᵁ W) W V (i.preimage_image_eq W).ge hl hd b
    rw [← i.appIso_hom' W,show Δ.appLE _ _ hd b = 0 from hb,map_zero] at e
    exact e.symm
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (hk hz)
  refine Ideal.mem_span_singleton.mpr ⟨(i.appIso W).inv c,?_⟩
  apply_fun (i.appIso W).hom
  · rw [map_mul,map_sub,stollAppSquare i j p u ep _ _ _ (j.preimage_image_eq V).ge hu hp,
      stollAppSquare i j q v eq _ _ _ (j.preimage_image_eq V).ge hv hq,ha]
    simpa using hc
  · exact (i.appIso W).commRingCatIsoToRingEquiv.injective

variable {k : Type} [Field k]

private theorem stollGlobalPair (X : Over (Spec (.of k))) (A : AbelianVariety k)
    (f : X ⟶ A.variety) :
    ∃ (Z : Scheme.{0}) (π₁ π₂ : Z ⟶ X.left) (diff : Z ⟶ A.variety.left)
      (Δ : X.left ⟶ Z), IsPullback π₁ π₂ X.hom X.hom ∧
      Δ ≫ π₁ = 𝟙 _ ∧ Δ ≫ π₂ = 𝟙 _ ∧ Δ ≫ diff = X.hom ≫ A.origin.left ∧
      (∀ (T : Over (Spec (.of k))) (u v : T ⟶ X) (q : T.left ⟶ Z),
        q ≫ π₁ = u.left → q ≫ π₂ = v.left →
        q ≫ diff = ((u ≫ f) * (v ≫ f)⁻¹).left) := by
  let P := pullback X.hom X.hom
  let π₁ : P ⟶ X.left := pullback.fst _ _
  let π₂ : P ⟶ X.left := pullback.snd _ _
  let Z := Over.mk (π₁ ≫ X.hom)
  let a : Z ⟶ X := Over.homMk π₁ rfl
  let b : Z ⟶ X := Over.homMk π₂ pullback.condition.symm
  let diff := (a ≫ f) * (b ≫ f)⁻¹
  let Δ := pullback.lift (𝟙 X.left) (𝟙 X.left) (rfl : 𝟙 X.left ≫ X.hom = 𝟙 X.left ≫ X.hom)
  have d₁ : Δ ≫ π₁ = 𝟙 _ := pullback.lift_fst _ _ _
  have d₂ : Δ ≫ π₂ = 𝟙 _ := pullback.lift_snd _ _ _
  refine ⟨P,π₁,π₂,diff.left,Δ,IsPullback.of_hasPullback _ _,d₁,d₂,?_,?_⟩
  · let q : X ⟶ Z := Over.homMk Δ
      (by change Δ ≫ π₁ ≫ X.hom = _; rw [← Category.assoc,d₁,Category.id_comp])
    let t : X ⟶ fieldSource k := Over.homMk X.hom (Category.comp_id _)
    have ha : q ≫ a = 𝟙 X := Over.OverMorphism.ext d₁
    have hb : q ≫ b = 𝟙 X := Over.OverMorphism.ext d₂
    have hh : q ≫ diff = t ≫ A.origin := by
      change q ≫ ((a ≫ f) * (b ≫ f)⁻¹) = t ≫ (1 : fieldSource k ⟶ A.variety)
      rw [MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc,← Category.assoc,ha,hb,
        mul_inv_cancel,MonObj.comp_one]
    exact congrArg (fun u : X ⟶ A.variety => u.left) hh

  · intro T u v q hq₁ hq₂
    let l : T ⟶ Z := Over.homMk q
      (by change q ≫ π₁ ≫ X.hom = _; rw [← Category.assoc,hq₁]; exact Over.w u)
    have ha : l ≫ a = u := Over.OverMorphism.ext hq₁
    have hb : l ≫ b = v := Over.OverMorphism.ext hq₂
    have ht : l ≫ diff = (u ≫ f) * (v ≫ f)⁻¹ := by
      unfold diff
      rw [MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc,← Category.assoc,ha,hb]
    exact congrArg (fun t : T ⟶ A.variety => t.left) ht

open TopologicalSpace
variable [CharZero k] [IsAlgClosed k]

private theorem stollTranscendentalSection (X : Over (Spec (.of k))) [IsIntegral X.left]
    [Algebra k X.left.functionField] (a : X.left.functionField)
    (ha : a ∉ Set.range (algebraMap k X.left.functionField)) :
    ∃ (U : X.left.Opens) (_ : Nonempty U) (_ : IsAffineOpen U) (t : Γ(X.left,U)),
      X.left.germToFunctionField U t = a ∧ Transcendental k a := by
  obtain ⟨V,hV,b,hb⟩ := X.left.presheaf.exists_germ_eq (x := genericPoint X.left) a
  obtain ⟨U,hU,hu,hsub⟩ := exists_isAffineOpen_mem_and_subset hV
  refine ⟨U,⟨⟨_,hu⟩⟩,hU,X.left.presheaf.map (homOfLE hsub).op b,?_,?_⟩
  · exact (X.left.presheaf.germ_res_apply (homOfLE hsub) _ hu b).trans hb
  · intro h
    have surj : Function.Bijective (algebraMap k (algebraicClosure k X.left.functionField)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    obtain ⟨c,hc⟩ := surj.2 ⟨_,mem_algebraicClosure_iff.mpr h⟩
    exact ha ⟨c,congrArg (fun w : algebraicClosure k X.left.functionField => (w : X.left.functionField)) hc⟩

theorem stollDiagonalExistence (X : Over (Spec (.of k))) [IsIntegral X.left]
    [LocallyOfFiniteType X.hom] [Algebra k X.left.functionField]
    [∀ x : fieldSource k ⟶ X, IsScalarTower k (stollStalk X x) X.left.functionField]
    (dim : topologicalKrullDim X.left ≤ 1) (a : X.left.functionField)
    (ha : a ∉ Set.range (algebraMap k X.left.functionField))
    (A : AbelianVariety k) {n : ℕ} (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (f : X ⟶ A.variety) :
    ∃ (U : X.left.Opens) (_ : Nonempty U) (_ : IsAffineOpen U) (t : Γ(X.left,U))
      (δ : Derivation k X.left.functionField X.left.functionField) (z : Fin n → X.left.functionField),
      letI : Algebra Γ(X.left,U) X.left.functionField := (X.left.germToFunctionField U).hom.toAlgebra
      X.left.germToFunctionField U t = a ∧ δ (X.left.germToFunctionField U t) = 1 ∧
      IsMapDifferential X U t A chart f (diagonalForms (F := k) (X.left.germToFunctionField U t) z) := by
  obtain ⟨U,hne,hU,t,ht,tr⟩ := stollTranscendentalSection X a ha
  obtain ⟨x,hx⟩ := (denseRange_pointSupport X).exists_mem_open U.isOpen
    (show (U : Set X.left).Nonempty from ⟨_,(Classical.choice hne).property⟩)
  letI : IsDomain Γ(X.left,U) := Function.Injective.isDomain
    (X.left.germToFunctionField U).hom (X.left.germToFunctionField_injective U)
  letI : Algebra Γ(X.left,U) X.left.functionField := (X.left.germToFunctionField U).hom.toAlgebra
  letI : IsScalarTower k Γ(X.left,U) X.left.functionField := stollAffineTower X U x hx
  letI : Algebra.FiniteType k Γ(X.left,U) := curve_section_finite U hU
  letI := tensor_noetherian k Γ(X.left,U)
  letI : CharZero (FractionRing Γ(X.left,U)) := charZero_of_injective_algebraMap
    (algebraMap k (FractionRing Γ(X.left,U))).injective
  have hd := curve_open_dimension X dim U hU
  have tr' : Transcendental k ((IsScalarTower.toAlgHom k Γ(X.left,U) X.left.functionField) t) := by
    change Transcendental k (X.left.germToFunctionField U t)
    rwa [ht]
  obtain ⟨_,D,hD⟩ := generic_affine_point _ hd t tr'
  obtain ⟨δ,hδ⟩ := transcendental_field_derivation_unrestricted tr
  obtain ⟨Z,p,q,diff,Δ,sq,dp,dq,dd,hglobal⟩ := stollGlobalPair X A f
  obtain ⟨T,i,oi,u,v,l,hpb,lu,lv,ep,eq,el⟩ := stollRestrictPair p q Δ X.hom sq dp dq hU.fromSpec
  rw [sectionAlgebra_fromSpec (A := X) U hU] at hpb
  have hv : l (⊥ : PrimeSpectrum Γ(X.left,U)) ∈ (i ≫ diff) ⁻¹ᵁ chart.U := by
    change (l ≫ i ≫ diff) (⊥ : PrimeSpectrum Γ(X.left,U)) ∈ chart.U
    rw [← Category.assoc,el,Category.assoc,dd]
    change A.origin.left (X.hom (hU.fromSpec (⊥ : PrimeSpectrum Γ(X.left,U)))) ∈ chart.U
    rw [show X.hom (hU.fromSpec (⊥ : PrimeSpectrum Γ(X.left,U))) = (⊥ : PrimeSpectrum k)
      from Subsingleton.elim (α := PrimeSpectrum k) _ _]
    exact chart.he
  obtain ⟨W,hw,V,⟨b,hb,basic⟩,hn,hl,hu,hv',hk⟩ :=
    diagonal_pullback_open hd D t hD u v l hpb lu lv ((i ≫ diff) ⁻¹ᵁ chart.U) hv
  let L := hU.fromSpec ''ᵁ V
  have sub : L ≤ U := by
    rintro _ ⟨y,_,rfl⟩
    exact hU.fromSpec_preimage_self.ge (show y ∈ (⊤ : (Spec Γ(X.left,U)).Opens) from trivial)
  have aff : IsAffineOpen L := by
    have he : L = X.left.basicOpen b := by
      have he' : V = hU.fromSpec ⁻¹ᵁ X.left.basicOpen b := by
        rw [basic,← fromSpec_basic hU,specBasic]
      apply le_antisymm
      · rintro _ ⟨y,hy,rfl⟩
        exact he'.le hy
      · intro z hz
        have hzu := X.left.basicOpen_le b hz
        change z ∈ (U : Set X.left) at hzu
        rw [← hU.range_fromSpec] at hzu
        obtain ⟨y,rfl⟩ := hzu
        exact ⟨y,he'.ge hz,rfl⟩
    rw [he]
    exact hU.basicOpen b
  letI : Nonempty L := ⟨⟨_,⟨_,hn,rfl⟩⟩⟩
  let s := X.left.presheaf.map (homOfLE sub).op t
  have hs : X.left.germToFunctionField L s = a := by
    have hm : genericPoint X.left ∈ L :=
      ((genericPoint_spec X.left).mem_open_set_iff L.isOpen).mpr (by simpa using (inferInstance : Nonempty L))
    exact (X.left.presheaf.germ_res_apply (homOfLE sub) _ hm t).trans ht
  obtain ⟨hp,hq,hΔ,hker⟩ := stollKernelTransfer i hU.fromSpec p q u v Δ l ep eq el V W hu hv' hl s
    (affineConst V t) (stollAppRestrict U hU V L sub (hU.fromSpec.preimage_image_eq V).ge t) hk
  have hdiff : i ''ᵁ W ≤ diff ⁻¹ᵁ chart.U := by
    rintro _ ⟨y,hy,rfl⟩
    exact hw hy
  obtain ⟨r,hr⟩ := diagonal_factor X L s A.trivialExtension chart (A.trivial_goodParameters chart good)
    Z (i ''ᵁ W) p q diff Δ hp hq hdiff hΔ dd hker
  exact ⟨L,inferInstance,aff,s,δ,fun j => X.left.germToFunctionField L (Δ.appLE _ _ hΔ (r j)),
    hs,by rw [hs,hδ],Z,p,q,diff,Δ,sq,dp,dq,hglobal,_,hp,hq,hdiff,hΔ,r,hr,rfl⟩
end Q484.Curve
