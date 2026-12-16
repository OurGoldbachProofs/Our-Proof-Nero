import Q484.Local.GeometricCounts
import Q484.Local.SinglePowerCount
import Q484.Local.RelativeCount
import Q484.Local.ReceivingIntersection
import Q484.Local.ChartPointLift

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

theorem orderedLoci {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    [IsAlgClosed L] (count : powerTorsionSource K L) (A : AbelianVariety K)
    {E : Over (Spec (.of K))} (j : E ⟶ A.variety) (hc : EffectiveCartierImmersion j.left)
    (g : ℕ) (hg : 0 < g) (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    (s : Spec (.of L) ⟶ Spec (.of K)) :
    ∃ C : ℕ, ∀ (N : ℕ) [NeZero N] {Lab W : Type} [Fintype W] [DecidableEq W]
      (gridCount : ℕ) (label : (Fin gridCount × Option W) → (W → ZMod N) →
        (Over.mk s ⟶ A.variety)),
      (∀ a, Function.Injective (label a)) → (∀ a t, label a t ^ N = 1) →
      ∀ S : Finset Lab, S.card = g+1 → ∀ a,
        (relativeSchemeLoci s j label g S a).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))) := by
  obtain ⟨C,hC⟩ := geometricCounts (closedTorsion_of_power count) A E j g hg hdim hc s
  refine ⟨C, ?_⟩
  intro N inst Lab W _ _ gridCount label hi ht
  exact relativeCount A j s g (hC N (NeZero.pos N)) label hi ht

theorem orderedLoci_chart {K L I : Type} [Field K] [NormedField L] [Algebra K L]
    (A : AbelianVariety K) {E : Over (Spec (.of K))} (j : E ⟶ A.variety)
    [IsClosedImmersion j.left] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (c : I) (cut : HyperplaneCut f c j.left)
    {Lab Fac Tor : Type} [Fintype Lab] [DecidableEq Lab] [Fintype Fac] [DecidableEq Fac]
    [Fintype Tor] [DecidableEq Tor]
    (label : Fac → Tor → (Over.mk (fieldSpecMap K L) ⟶ A.variety)) (g : ℕ)
    (u : Lab → Fac → Tor)
    (avoid : u ∉ (Finset.powersetCard (g+1) (Finset.univ : Finset Lab)).biUnion
      (fun S => incidenceSamples S
        (productLoci (relativeSchemeLoci (fieldSpecMap K L) j label g S)))) :
    ∀ a, ∀ S ∈ Finset.powersetCard (g+1) (Finset.univ : Finset Lab),
      ¬ ∃ x : Over.mk (fieldSpecMap K L) ⟶ A.variety, ∀ i ∈ S,
        ¬ Main.inChart ((label a (u i a) * x).left ≫ f) c := by
  rintro a S hs ⟨x,hx⟩
  apply relativeSchemeLoci_empty (fieldSpecMap K L) j label g u avoid a S hs
  exact ⟨x,fun i hi => (chartPointLift j f c (hyperplane_range f c j.left cut) _).mpr (hx i hi)⟩

end Q484.Local
