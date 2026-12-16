import Q484.Local.UniformChartBound
import Q484.Local.HyperplaneIdeal
import Q484.Local.IdealCut

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

variable {I K : Type} [Field K] [Finite I]

theorem exists_hyperplane_cut (A : Over (Spec (.of K))) [QuasiSeparatedSpace A.left]
    (f : A.left ⟶ space I K) [IsClosedImmersion f] (c : I) :
    ∃ (E : Over (Spec (.of K))) (j : E ⟶ A), IsClosedImmersion j.left ∧
      HyperplaneCut f c j.left := by
  obtain ⟨J,hJ⟩ := hyperplaneIdeal f c
  exact idealCut_exists (A := A) J f c hJ

/-- The fixed projective embedding and one nonempty standard open determine
the constant, before the level, the labels or the sampled subset are chosen. -/
theorem projectiveIntersection [CharZero K] [IsAlgClosed K]
    (fw : fixedIncidenceIntersectionInput K)
    (A : AbelianVariety K)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f] (c : I)
    (hn : Nonempty (f ⁻¹ᵁ U K c))
    (g : ℕ) (hg : 0 < g) (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N →
      ∀ {Lab Tor : Type} [Fintype Tor] [DecidableEq Tor]
        (label : Tor → (fieldSource K ⟶ A.variety)),
        Function.Injective label → (∀ t, label t ^ N = 1) →
        ∀ S : Finset Lab, S.card = g+1 →
          (outsideTuples A f c label S).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))) := by
  have : QuasiSeparatedSpace A.variety.left := quasiSeparatedSpace_of_quasiSeparated A.variety.hom
  obtain ⟨E,j,hj,cut⟩ := exists_hyperplane_cut A.variety f c
  exact uniformChartBound_of_cut A f c fw hn j cut g hg hdim

end Q484.Local
