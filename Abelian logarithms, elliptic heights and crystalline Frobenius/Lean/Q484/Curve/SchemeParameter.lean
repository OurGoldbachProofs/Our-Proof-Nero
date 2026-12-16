import Q484.Curve.NormalizedFlow
import Q484.Curve.TranscendentalSupport

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Filter Topology
attribute [local instance] sectionAlgebra
variable {F L : Type} [Field F] [NontriviallyNormedField L] [Algebra F L]
    {X : Over (Spec (.of F))} (U : X.left.Opens) (hu : IsAffineOpen U)

include hu in
theorem curve_section_finite [LocallyOfFiniteType X.hom] :
    Algebra.FiniteType F Γ(X.left, U) := by
  have hf := X.hom.finiteType_appLE (isAffineOpen_top _) hu (by simp)
  have hi : (Scheme.ΓSpecIso (.of F)).inv.hom.FiniteType := by
    apply RingHom.FiniteType.of_surjective
    intro a
    refine ⟨(Scheme.ΓSpecIso (.of F)).hom a, ?_⟩
    exact congrArg (fun g : Γ(Spec (.of F), ⊤) ⟶ Γ(Spec (.of F), ⊤) => g a)
      (Scheme.ΓSpecIso (.of F)).hom_inv_id
  exact hf.comp hi

include hu in
theorem curve_section_character (g : Γ(X.left, U) →ₐ[F] L) :
    ∃ (x : Over.mk (fieldSpecMap F L) ⟶ X) (hx : x.left (⊥ : PrimeSpectrum L) ∈ U),
      ambientEval U x hx = g := by
  let x : Over.mk (fieldSpecMap F L) ⟶ X :=
    Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ hu.fromSpec) (by
      rw [Category.assoc, sectionAlgebra_fromSpec (A := X) U hu, ← Spec.map_comp]
      unfold fieldSpecMap
      apply congrArg Spec.map
      ext k
      exact g.commutes k)
  have hx : x.left (⊥ : PrimeSpectrum L) ∈ U := by
    change hu.fromSpec (Spec.map (CommRingCat.ofHom g.toRingHom) (⊥ : PrimeSpectrum L)) ∈
      (U : Set X.left)
    rw [← hu.range_fromSpec]
    exact Set.mem_range_self _
  refine ⟨x,hx,?_⟩
  have he : CommRingCat.ofHom (ambientEval U x hx).toRingHom = CommRingCat.ofHom g.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono hu.fromSpec).mp
    exact ambientEval_fromSpec U x hx hu
  exact AlgHom.ext fun a => ConcreteCategory.congr_hom he a

include hu in
theorem parameter_of_regular_derivation [LocallyOfFiniteType X.hom] [CharZero L]
    [CompleteSpace L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (ultra : ∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : Over.mk (fieldSpecMap F L) ⟶ X) (hx : x.left (⊥ : PrimeSpectrum L) ∈ U)
    (D : Derivation F Γ(X.left, U) Γ(X.left, U)) (t : Γ(X.left, U))
    (ht : ambientEval U x hx (D t) ≠ 0) :
    ∃ (y : L → (Over.mk (fieldSpecMap F L) ⟶ X))
      (hy : ∀ z, (y z).left (⊥ : PrimeSpectrum L) ∈ U), y 0 = x ∧
      (∀ a, AnalyticAt L (fun z => sectionValue U a (y z).left (hy z)) 0) ∧
      (fun z => sectionValue U t (y z).left (hy z)) =ᶠ[𝓝 0]
        fun z => sectionValue U t x.left hx + z := by
  let _ := curve_section_finite U hu
  obtain ⟨g,hg,ha,he⟩ := affine_normalized_flow p ultra D (ambientEval U x hx) t ht
  choose y hy hv using fun z => curve_section_character U hu (g z)
  have heval (z : L) (a : Γ(X.left, U)) : sectionValue U a (y z).left (hy z) = g z a :=
    DFunLike.congr_fun (hv z) a
  refine ⟨y,hy,?_,?_,?_⟩
  · apply Over.OverMorphism.ext
    rw [← ambientEval_fromSpec U (y 0) (hy 0) hu, hv, hg]
    exact ambientEval_fromSpec U x hx hu
  · intro a
    simp only [heval]
    exact ha a
  · simp only [heval]
    exact he

end Q484.Curve
