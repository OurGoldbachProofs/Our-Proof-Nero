import Q484.Rank.PowerExistence
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

private theorem familyObject_aux {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {I : Type} (A : I → C) [∀ i, GrpObj (A i)] [∀ i, IsCommMonObj (A i)] [HasLimitsOfShape (Discrete I) C] :
    ∃ (X : C) (_ : GrpObj X) (_ : IsCommMonObj X) (π : ∀ i, X ⟶ A i),
      (∀ i, IsMonHom (π i)) ∧ Nonempty (IsLimit (Fan.mk (f := A) X π)) := by
  let F : I → Grp C := fun i => Grp.mk (A i)
  let P := ∏ᶜ F
  let π : ∀ i, P.X ⟶ A i := fun i => (Limits.Pi.π F i).hom.hom
  have hp : ∀ i, IsMonHom (π i) := by
    intro i
    unfold π
    infer_instance
  have h : IsLimit (Fan.mk (f := A) P.X π) :=
    isLimitOfHasProductOfPreservesLimit (Grp.forget C) F
  have hc : IsCommMonObj P.X := by
    apply (isCommMonObj_iff_isMulCommutative P.X).mpr
    intro Y
    refine ⟨⟨?_⟩⟩
    intro x y
    apply Fan.IsLimit.hom_ext h
    intro i
    change (x * y) ≫ π i = (y * x) ≫ π i
    rw [MonObj.mul_comp, MonObj.mul_comp, mul_comm]
  exact ⟨P.X, P.grp, hc, π, hp, ⟨h⟩⟩

theorem familyObject {K : Type} [Field K] {I : Type} [Fintype I] (A : I → AbelianVariety K) :
    ∃ (X : Over (Spec (.of K))) (_ : GrpObj X) (_ : IsCommMonObj X)
      (π : ∀ i, X ⟶ (A i).variety), (∀ i, IsMonHom (π i)) ∧
        Nonempty (IsLimit (Fan.mk (f := fun i : I => (A i).variety) X π)) :=
  familyObject_aux (fun i => (A i).variety)

end Q484.Curve

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory

private theorem familyProperty {S : Scheme.{0}} (W : MorphismProperty Scheme.{0})
    [W.IsStableUnderComposition] [W.IsStableUnderBaseChange]
    (hiso : ∀ {Y Z : Scheme.{0}} (f : Y ⟶ Z) [IsIso f], W f) {I : Type} [Finite I] {X : I → Over S} {P : Over S}
    (π : ∀ i, P ⟶ X i) (h : IsLimit (Fan.mk (f := X) P π))
    (hX : ∀ i, W (X i).hom) : W P.hom := by
  let R : ObjectProperty (Over S) := fun Y => W Y.hom
  have : R.IsClosedUnderIsomorphisms := by
    constructor
    intro Y Z e hY
    change W Z.hom
    have : IsIso e.inv.left := (Over.forget S).map_isIso e.inv
    rw [← Over.w e.inv]
    exact W.comp_mem _ _ (hiso e.inv.left) hY
  have : R.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨F, _⟩
    let e : limit F ≅ 𝟙_ (Over S) := IsLimit.conePointsIsoOfNatIso
      (limit.isLimit F) isTerminalTensorUnit F.uniqueFromEmpty
    exact R.prop_of_iso e.symm (hiso (𝟙 S))
  have : R.IsClosedUnderBinaryProducts := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨F, hF⟩
    let Y := F.obj ⟨WalkingPair.left⟩
    let Z := F.obj ⟨WalkingPair.right⟩
    let e : limit F ≅ Y ⊗ Z := IsLimit.conePointsIsoOfNatIso
      (limit.isLimit F) (tensorProductIsBinaryProduct Y Z) (diagramIsoPair F)
    apply R.prop_of_iso e.symm
    change W (pullback.fst Y.hom Z.hom ≫ Y.hom)
    exact W.comp_mem _ _ (W.pullback_fst _ _ (hF ⟨WalkingPair.right⟩)) (hF ⟨WalkingPair.left⟩)
  have : R.IsClosedUnderFiniteProducts := ObjectProperty.IsClosedUnderFiniteProducts.mk'
  exact R.prop_of_isLimit_fan h hX

variable {K : Type} [Field K] {I : Type} (A : I → AbelianVariety K) (P : Over (Spec (.of K))) [Fintype I] (π : ∀ i, P ⟶ (A i).variety)
    (h : IsLimit (Fan.mk (f := fun i : I => (A i).variety) P π))

include h in
theorem familyProper : IsProper P.hom :=
  familyProperty @IsProper (by intros; infer_instance) π h (fun i => (A i).proper)

include h in
theorem familySmooth : Smooth P.hom :=
  familyProperty @Smooth (by intros; infer_instance) π h (fun i => (A i).smooth)

end Q484.Curve

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

theorem familyAxis {K L : Type} [Field K] [Field L] [Algebra K L]
    {I : Type} (A : I → AbelianVariety K) (P : Over (Spec (.of K)))
    (π : ∀ i, P ⟶ (A i).variety)
    (h : IsLimit (Fan.mk (f := fun i : I => (A i).variety) P π))
    (x y : Over.mk (fieldSpecMap K L) ⟶ P) (i : I)
    (he : ∀ j, j ≠ i → x ≫ π j = y ≫ π j) :
    ∃ u : (ambientBase (A i).variety L).left ⟶ (ambientBase P L).left,
      (ambientBasePoint (x ≫ π i)).left ≫ u = (ambientBasePoint x).left ∧
      (ambientBasePoint (y ≫ π i)).left ≫ u = (ambientBasePoint y).left := by
  classical
  let T := Over.mk (pullback.snd (A i).variety.hom (fieldSpecMap K L) ≫ fieldSpecMap K L)
  let a : T ⟶ (A i).variety := Over.homMk (pullback.fst _ _) pullback.condition
  let b : T ⟶ Over.mk (fieldSpecMap K L) := Over.homMk (pullback.snd _ _) rfl
  let d : ∀ j, T ⟶ (A j).variety := fun j => if hj : j = i then hj.symm ▸ a else b ≫ x ≫ π j
  let f : T ⟶ P := Fan.IsLimit.lift h d
  let u : (ambientBase (A i).variety L).left ⟶ (ambientBase P L).left :=
    pullback.lift f.left (pullback.snd (A i).variety.hom (fieldSpecMap K L)) (Over.w f)
  have hu (z : Over.mk (fieldSpecMap K L) ⟶ P)
      (hz : ∀ j, j ≠ i → x ≫ π j = z ≫ π j) :
      (ambientBasePoint (z ≫ π i)).left ≫ u = (ambientBasePoint z).left := by
    let t : Over.mk (fieldSpecMap K L) ⟶ T :=
      Over.homMk (ambientBasePoint (z ≫ π i)).left (by
        change (ambientBasePoint (z ≫ π i)).left ≫
          pullback.snd _ _ ≫ fieldSpecMap K L = fieldSpecMap K L
        rw [← Category.assoc, ambientBasePoint_snd, Category.id_comp])
    have ht : t ≫ f = z := by
      apply Fan.IsLimit.hom_ext h
      intro j
      change (t ≫ f) ≫ π j = z ≫ π j
      rw [Category.assoc, show f ≫ π j = d j from Fan.IsLimit.fac h d j]
      by_cases hj : j = i
      · subst j
        rw [show d i = a by simp [d]]
        exact Over.OverMorphism.ext (ambientBasePoint_fst (z ≫ π i))
      · have hb : t ≫ b = 𝟙 _ := Over.OverMorphism.ext (ambientBasePoint_snd (z ≫ π i))
        rw [show d j = b ≫ x ≫ π j by simp [d, hj], ← Category.assoc, hb, Category.id_comp]
        exact hz j hj
    apply pullback.hom_ext
    · rw [Category.assoc, show u ≫ pullback.fst _ _ = f.left from pullback.lift_fst _ _ _,
        ambientBasePoint_fst]
      exact congrArg (fun w : Over.mk (fieldSpecMap K L) ⟶ P => w.left) ht
    · rw [Category.assoc, show u ≫ pullback.snd _ _ =
        pullback.snd (A i).variety.hom (fieldSpecMap K L) from pullback.lift_snd _ _ _,
        ambientBasePoint_snd, ambientBasePoint_snd]
  exact ⟨u, hu x (fun _ _ => rfl), hu y he⟩

end Q484.Curve

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

variable {K : Type} [Field K] {I : Type} (A : I → AbelianVariety K) (P : Over (Spec (.of K))) (π : ∀ i, P ⟶ (A i).variety)
    (h : IsLimit (Fan.mk (f := fun i : I => (A i).variety) P π))

include h in
private theorem familyComponent
    (x y : Over.mk (fieldSpecMap K (AlgebraicClosure K)) ⟶ P)
    (s : Finset I) (hs : ∀ j, j ∉ s → x ≫ π j = y ≫ π j) :
    connectedComponent (pointSupport (ambientBase P (AlgebraicClosure K)) (ambientBasePoint x)) =
    connectedComponent (pointSupport (ambientBase P (AlgebraicClosure K)) (ambientBasePoint y)) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have he : x = y := Fan.IsLimit.hom_ext h x y (fun j => hs j (by simp))
    rw [he]
  | @insert i s hi ih =>
    let c := fun j => if j = i then y ≫ π j else x ≫ π j
    let z := Fan.IsLimit.lift h c
    have hz (j : I) : z ≫ π j = c j := Fan.IsLimit.fac h c j
    have hxz (j : I) (hj : j ≠ i) : x ≫ π j = z ≫ π j := by
      rw [hz, show c j = x ≫ π j from if_neg hj]
    have hzy (j : I) (hj : j ∉ s) : z ≫ π j = y ≫ π j := by
      rw [hz]
      by_cases hji : j = i
      · exact if_pos hji
      · exact (if_neg hji).trans (hs j (by simp [hji, hj]))
    refine Eq.trans ?_ (ih z hzy)
    obtain ⟨u, hu, hv⟩ := familyAxis A P π h x z i hxz
    letI : ConnectedSpace ↥(ambientBase (A i).variety (AlgebraicClosure K)).left := (A i).connected
    apply connectedComponent_eq
    refine (isPreconnected_range u.continuous).subset_connectedComponent ?_ ?_
    · exact ⟨pointSupport _ (ambientBasePoint (x ≫ π i)),
        congrArg (fun f : Spec (.of (AlgebraicClosure K)) ⟶
          (ambientBase P (AlgebraicClosure K)).left =>
            f (⊥ : PrimeSpectrum (AlgebraicClosure K))) hu⟩
    · exact ⟨pointSupport _ (ambientBasePoint (z ≫ π i)),
        congrArg (fun f : Spec (.of (AlgebraicClosure K)) ⟶
          (ambientBase P (AlgebraicClosure K)).left =>
            f (⊥ : PrimeSpectrum (AlgebraicClosure K))) hv⟩

include h in
theorem familyConnected [Fintype I] [LocallyOfFiniteType P.hom] :
    ConnectedSpace ↥(pullback P.hom (fieldSpecMap K (AlgebraicClosure K)) : Scheme.{0}) := by
  let B := ambientBase P (AlgebraicClosure K)
  let x : Over.mk (fieldSpecMap K (AlgebraicClosure K)) ⟶ P :=
    Fan.IsLimit.lift h (fun i => (0 : (A i).pointsOver (AlgebraicClosure K)).toMul)
  let b := pointSupport B (ambientBasePoint x)
  change ConnectedSpace ↥B.left
  have : LocallyOfFiniteType B.hom := by
    change LocallyOfFiniteType (pullback.snd P.hom (fieldSpecMap K (AlgebraicClosure K)))
    infer_instance
  have hd : DenseRange (pointSupport B) := denseRange_pointSupport B
  have hc : Set.range (pointSupport B) ⊆ connectedComponent b := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨y, rfl⟩ := (ambientPointEquiv P (AlgebraicClosure K)).surjective u
    exact connectedComponent_eq_iff_mem.mp
      (familyComponent A P π h y x Finset.univ (fun j hj => (hj (Finset.mem_univ j)).elim))
  have he : connectedComponent b = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    exact closure_minimal hc isClosed_connectedComponent (hd z)
  refine { toPreconnectedSpace := preconnectedSpace_iff_univ.mpr ?_, toNonempty := ⟨b⟩ }
  rw [← he]
  exact isPreconnected_connectedComponent

end
end Q484.Curve

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

theorem existsAbelianFamily {K I : Type} [Field K] [Fintype I] (A : I → AbelianVariety K) :
    ∃ (P : AbelianVariety K) (π : ∀ i, P.variety ⟶ (A i).variety),
      (∀ i, IsMonHom (π i)) ∧ Nonempty (IsLimit (Fan.mk (f := fun i : I => (A i).variety) P.variety π)) := by
  obtain ⟨X, g, c, π, hm, ⟨h⟩⟩ := familyObject A
  letI := familySmooth A X π h
  let P : AbelianVariety K :=
    { variety := X
      group := g
      comm := c
      smooth := familySmooth A X π h
      proper := familyProper A X π h
      connected := familyConnected A X π h }
  exact ⟨P,π,hm,⟨h⟩⟩

end Q484.Curve

