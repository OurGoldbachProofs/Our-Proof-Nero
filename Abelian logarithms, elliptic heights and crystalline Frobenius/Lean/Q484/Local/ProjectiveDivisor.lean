import Q484.Local.ProjectiveIntersection

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart

namespace Q484.Local

/-- A single divisor, with the specified scheme structure, detects the
missing chart and the vanishing normalized coordinate over every extension. -/
theorem projectiveDivisor {I K : Type} [Field K] [Finite I]
    (A : AbelianVariety K) (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (c : I) (hn : Nonempty (f ⁻¹ᵁ U K c)) :
    ∃ (E : Over (Spec (.of K))) (j : E ⟶ A.variety),
      EffectiveCartierImmersion j.left ∧ HyperplaneCut f c j.left ∧
      ∀ (L : Type) [NormedField L] [Algebra K L]
        (x : Over.mk (fieldSpecMap K L) ⟶ A.variety),
        ((∃ y : Over.mk (fieldSpecMap K L) ⟶ E, y ≫ j = x) ↔
          ¬ Main.inChart (x.left ≫ f) c) ∧
        ∀ z : I → L, Main.Normalized (x.left ≫ f) z →
          ((∃ y : Over.mk (fieldSpecMap K L) ⟶ E, y ≫ j = x) ↔ z c = 0) := by
  have : QuasiSeparatedSpace A.variety.left := quasiSeparatedSpace_of_quasiSeparated A.variety.hom
  have : AlgebraicGeometry.IsIntegral A.variety.left := Q484.Projection.abelian_integral A
  obtain ⟨E,j,hj,cut⟩ := exists_hyperplane_cut A.variety f c
  refine ⟨E,j,hyperplane_cartier f c j.left hn cut,cut,?_⟩
  intro L _ _ x
  exact ⟨chartPointLift j f c (hyperplane_range f c j.left cut) x,
    fun _ hz => chartCut_zero j f c cut x hz⟩

end Q484.Local
