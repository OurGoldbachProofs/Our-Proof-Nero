import Q484.Curve.ParameterCoverage

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Filter Topology
attribute [local instance] sectionAlgebra fieldPointTopology
variable {F L : Type} [Field F] [IsAlgClosed F] [NontriviallyNormedField L]
  [Algebra F L] {X : Over (Spec (.of F))}

theorem regular_transcendental_value (U : X.left.Opens) (hu : IsAffineOpen U)
    (x : Over.mk (fieldSpecMap F L) ⟶ X) (hx : x.left (⊥ : PrimeSpectrum L) ∈ U)
    (hn : ∀ a : Spec (.of F) ⟶ X.left, a ≫ X.hom = 𝟙 _ →
      fieldSpecMap F L ≫ a ≠ x.left) :
    ∃ t : Γ(X.left, U), Transcendental F (sectionValue U t x.left hx) := by
  classical
  by_contra h
  let g := ambientEval U x hx
  have hval (t : Γ(X.left, U)) : IsAlgebraic F (g t) := by
    by_contra ht
    exact h ⟨t,ht⟩
  letI : Algebra.IsIntegral F g.range := ⟨by
    rintro ⟨z,t,rfl⟩
    exact (isIntegral_algHom_iff g.range.val (fun _ _ he => Subtype.ext he)).mp
      (hval t).isIntegral⟩
  have hb : Function.Bijective (algebraMap F g.range) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e := AlgEquiv.ofBijective (Algebra.ofId F g.range) hb
  let f := e.symm.toAlgHom.comp g.rangeRestrict
  let a := Spec.map (CommRingCat.ofHom f.toRingHom) ≫ hu.fromSpec
  apply hn a
  · unfold a
    rw [Category.assoc, sectionAlgebra_fromSpec (A := X) U hu, ← Spec.map_comp,
      ← Spec.map_id]
    apply congrArg Spec.map
    ext b
    exact f.commutes b
  · unfold a fieldSpecMap
    rw [← Category.assoc, ← Spec.map_comp, ← ambientEval_fromSpec U x hx hu]
    apply congrArg (fun k => Spec.map k ≫ hu.fromSpec)
    ext t
    exact congrArg (fun z : g.range => (z : L)) (e.apply_symm_apply (g.rangeRestrict t))

theorem nondescending_parameter_chart [CharZero F] [CharZero L] [CompleteSpace L]
    [LocallyOfFiniteType X.hom] (U : X.left.Opens) (hu : IsAffineOpen U)
    [IsDomain Γ(X.left, U)] (hr : Algebra.trdeg F Γ(X.left, U) ≤ 1)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (ultra : ∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : Over.mk (fieldSpecMap F L) ⟶ X) (hx : x.left (⊥ : PrimeSpectrum L) ∈ U)
    (hn : ∀ a : Spec (.of F) ⟶ X.left, a ≫ X.hom = 𝟙 _ →
      fieldSpecMap F L ≫ a ≠ x.left) :
    ∃ t : Γ(X.left, U), Transcendental F (sectionValue U t x.left hx) ∧
    ∃ (y : L → (Over.mk (fieldSpecMap F L) ⟶ X))
      (hy : ∀ z, (y z).left (⊥ : PrimeSpectrum L) ∈ U), y 0 = x ∧
      (∀ a, AnalyticAt L (fun z => sectionValue U a (y z).left (hy z)) 0) ∧
      ((fun z => sectionValue U t (y z).left (hy z)) =ᶠ[𝓝 0]
        fun z => sectionValue U t (y 0).left (hy 0) + z) ∧
      ∀ᶠ w in 𝓝 x, y (totalEval U x hx w t - sectionValue U t x.left hx) = w := by
  obtain ⟨t,ht⟩ := regular_transcendental_value U hu x hx hn
  exact ⟨t,ht,transcendental_parameter_chart U hu hr p ultra x hx t ht⟩

end Q484.Curve
