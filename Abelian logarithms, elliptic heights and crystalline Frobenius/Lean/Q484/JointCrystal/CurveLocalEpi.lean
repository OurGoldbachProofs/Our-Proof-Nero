import Q484.Geometry.TorsorLocal
import Q484.Projection.VeroneseGlue

open CategoryTheory AlgebraicGeometry
namespace Q484.JointCrystal
open Q484.Projection

set_option backward.isDefEq.respectTransparency false
universe u v

theorem curveLocalEpi {X Y : Scheme.{u}} (p : X ⟶ Y)
    {I : Type v} (U : I → Y.Opens) (cover : iSup U = ⊤)
    (s : ∀ i, (U i).toScheme ⟶ X) (hs : ∀ i, s i ≫ p = (U i).ι) :
    EffectiveEpi p := by
  have desc {W : Scheme.{u}} (e : X ⟶ W)
      (h : ∀ {Z : Scheme.{u}} (a b : Z ⟶ X), a ≫ p = b ≫ p → a ≫ e = b ≫ e) :
      ∃ m : Y ⟶ W, ∀ i, (U i).ι ≫ m = s i ≫ e := by
    apply Veronese.glue U cover
    intro i j T a b hab
    rw [← Category.assoc,← Category.assoc]
    apply h
    rw [Category.assoc,Category.assoc,hs,hs,hab]
  refine ⟨⟨⟨fun e h => (desc e h).choose,?_,?_⟩⟩⟩
  · intro W e h
    let V : I → X.Opens := fun i => p ⁻¹ᵁ U i
    have hV : iSup V = ⊤ := by
      apply top_unique
      intro x _
      have hx : p x ∈ iSup U := by rw [cover]; trivial
      obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,hi⟩
    apply Veronese.hom_ext V hV
    intro i
    have hr : Set.range ((V i).ι ≫ p) ⊆ Set.range (U i).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z,rfl⟩
      exact z.property
    let t := IsOpenImmersion.lift (U i).ι ((V i).ι ≫ p) hr
    have ht : t ≫ (U i).ι = (V i).ι ≫ p := IsOpenImmersion.lift_fac _ _ _
    rw [← Category.assoc,← ht,Category.assoc,(desc e h).choose_spec,← Category.assoc]
    apply h
    rw [Category.assoc,hs,ht]
  · intro W e h m hm
    apply Veronese.hom_ext U cover
    intro i
    rw [(desc e h).choose_spec,← hs i,Category.assoc,hm]

theorem curveOverLocalEpi {S : Scheme.{u}} {X Y : Over S} (p : X ⟶ Y)
    {I : Type v} (U : I → Y.left.Opens) (cover : iSup U = ⊤)
    (s : ∀ i, (U i).toScheme ⟶ X.left) (hs : ∀ i, s i ≫ p.left = (U i).ι) :
    EffectiveEpi p.left :=
  curveLocalEpi p.left U cover s hs

theorem curveChartEpi {S : Scheme.{u}} {X Y : Over S} (p : X ⟶ Y)
    {I : Type v} {T : I → Over S} (s : ∀ i, T i ⟶ X)
    [∀ i, IsOpenImmersion (s i ≫ p).left]
    (cover : ∀ y : Y.left, ∃ i, y ∈ Set.range (s i ≫ p).left) :
    EffectiveEpi p.left := by
  let U := fun i => (s i ≫ p).left.opensRange
  have h : iSup U = ⊤ := by
    apply top_unique
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr (cover y)
  have hr (i : I) : Set.range (U i).ι ⊆ Set.range (s i ≫ p).left := by
    rw [Scheme.Opens.range_ι]
    exact Set.Subset.rfl
  apply curveOverLocalEpi p U h
    (fun i => IsOpenImmersion.lift (s i ≫ p).left (U i).ι (hr i) ≫ (s i).left)
  intro i
  rw [Category.assoc]
  exact IsOpenImmersion.lift_fac (s i ≫ p).left (U i).ι (hr i)

open Q484.Geometry

theorem curveLocalSectionEpi {K : Type u} [Field K] {X Y : Over (Spec (.of K))} (p : X ⟶ Y)
    (h : ∀ a : Y.left, ∃ V : Y.left.Opens, a ∈ V ∧
      ∃ s : openSource Y V ⟶ X, s ≫ p = openArrow Y V) : EffectiveEpi p.left := by
  choose V mem sec using h
  choose s hs using sec
  have cover : iSup V = ⊤ := by
    apply top_unique
    intro a _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a,mem a⟩
  apply curveOverLocalEpi p V cover (fun a => (s a).left)
  intro a
  exact congrArg (fun t : openSource Y (V a) ⟶ Y => t.left) (hs a)

end Q484.JointCrystal
