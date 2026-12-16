import Q484.Local.ChartLoci

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local
noncomputable section

variable {I K : Type} [Field K] (A : AbelianVariety K)
    (f : A.variety.left ⟶ space I K) (c : I)

/-- Count the tuples with a common point outside a fixed coordinate chart
after all the specified translations. This definition uses no divisor model. -/
def outsideTuples {Lab Tor : Type} [Fintype Tor] [DecidableEq Tor]
    (label : Tor → (fieldSource K ⟶ A.variety)) (S : Finset Lab) : Finset (↥S → Tor) :=
  Finset.univ.filter fun t => ∃ x : fieldSource K ⟶ A.variety,
    ∀ i, pointSupport A.variety (label (t i) * x) ∉ f ⁻¹ᵁ U K c

theorem uniformChartBound_of_cut [CharZero K] [IsAlgClosed K] [IsClosedImmersion f]
    (fw : fixedIncidenceIntersectionInput K) (hn : Nonempty (f ⁻¹ᵁ U K c))
    {E : Over (Spec (.of K))} (j : E ⟶ A.variety) [IsClosedImmersion j.left]
    (cut : HyperplaneCut f c j.left)
    (g : ℕ) (hg : 0 < g) (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N →
      ∀ {Lab Tor : Type} [Fintype Tor] [DecidableEq Tor]
        (label : Tor → (fieldSource K ⟶ A.variety)),
        Function.Injective label → (∀ t, label t ^ N = 1) →
        ∀ S : Finset Lab, S.card = g+1 →
          (outsideTuples A f c label S).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))) := by
  obtain ⟨C,hC⟩ := chartIntersection_uniform c fw A j f hn cut g hg hdim
  refine ⟨C, ?_⟩
  intro N hN Lab Tor _ _ label hi ht S hS
  refine (Finset.card_le_card ?_).trans
    (hC N hN (fun _ : Unit => label) (fun _ => hi) (fun _ => ht) S hS ())
  intro t h
  exact chartLoci_cover j f c cut (fun _ : Unit => label) g S hS () t (Finset.mem_filter.mp h).2

end
end Q484.Local
