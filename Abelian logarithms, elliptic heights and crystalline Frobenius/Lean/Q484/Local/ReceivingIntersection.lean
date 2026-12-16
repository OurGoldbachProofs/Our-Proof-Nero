import Q484.Local.GeometricIntersection
import Q484.Local.ProjectiveIntersection
import Q484.Local.FiniteGroundMaps
import Q484.Local.RelativeTorsion

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

variable {K L I : Type} [Field K] [NumberField K] [Field L] [CharZero L]
    [IsAlgClosed L] [Finite I] (fw : geometricIntersectionInput K L)
    (A : AbelianVariety K) (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (c : I) (hn : Nonempty (f ⁻¹ᵁ U K c)) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)

include fw hn hg hdim in
theorem receivingIntersection :
    ∃ (E : Over (Spec (.of K))) (j : E ⟶ A.variety) (C : ℕ),
      IsClosedImmersion j.left ∧ HyperplaneCut f c j.left ∧
      ∀ s : Spec (.of L) ⟶ Spec (.of K), ∀ N : ℕ, 0 < N →
        geometricIntersectionAt A j s g C N := by
  have : QuasiSeparatedSpace A.variety.left := quasiSeparatedSpace_of_quasiSeparated A.variety.hom
  have : AlgebraicGeometry.IsIntegral A.variety.left := Q484.Projection.abelian_integral A
  have : Finite (Spec (.of L) ⟶ Spec (.of K)) := finiteGroundMaps K L
  obtain ⟨E,j,hj,cut⟩ := exists_hyperplane_cut A.variety f c
  obtain ⟨C,hC⟩ := geometricIntersection_uniform A j g fw hg hdim
    (hyperplane_cartier f c j.left hn cut)
  exact ⟨E,j,C,hj,cut,hC⟩

include fw hn hg hdim in
theorem receivingTorsionBound :
    ∃ C : ℕ, ∀ [Algebra K L], ∀ N : ℕ, 0 < N →
      ∃ B : Finset (A.pointsOver L), B.card ≤ C * N ^ (2*(g-1)) ∧
        ∀ x : A.pointsOver L, x ∈ B ↔ N • x = 0 ∧
          x.toMul.left (⊥ : PrimeSpectrum L) ∉ f ⁻¹ᵁ U K c := by
  obtain ⟨E,j,C,hj,cut,hC⟩ := receivingIntersection fw A f c hn g hg hdim
  refine ⟨C, ?_⟩
  intro alg N hN
  obtain ⟨T,hT,ht⟩ := (hC (fieldSpecMap K L) N hN).1
  let bad := fun x : A.pointsOver L => N • x = 0 ∧
    x.toMul.left (⊥ : PrimeSpectrum L) ∉ f ⁻¹ᵁ U K c
  refine ⟨(relativePointFinset A T).filter bad, (Finset.card_filter_le _ _).trans
    ((relativePointFinset_card A T).le.trans ht), fun x => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hx => ⟨?_,hx⟩⟩
  apply (relativePointFinset_mem A T x).mpr
  apply hT x.toMul ((relativeTorsion A x N).mp hx.1)
  rw [hyperplane_range f c j.left cut]
  exact hx.2

end Q484.Local
