import Q484.Geometry.ExpAnalytic
import Q484.Geometry.ExpLaw
import Q484.Geometry.LocalInverse
import Q484.Geometry.InverseCoordinates

namespace Q484.Geometry
open Filter Topology

theorem analytic_coordinates_of_flow {K G : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [AddCommGroup G] [TopologicalSpace G] {d : ℕ}
    (E : (Fin d → K) → G) (t : G → (Fin d → K))
    (hE : ContinuousAt E 0) (hE0 : E 0 = 0)
    (ht : ContinuousAt t 0) (ht0 : t 0 = 0)
    (hinj : ∃ U ∈ 𝓝 (0 : G), Set.InjOn t U)
    (hadd : ∀ᶠ z : (Fin d → K) × (Fin d → K) in 𝓝 0, E (z.1 + z.2) = E z.1 + E z.2)
    (hg : AnalyticAt K (t ∘ E) 0)
    (axes : ∀ i : Fin d, HasDerivAt (fun z : K => t (E (Pi.single i z)))
      (Pi.single i 1) 0) :
    ∃ s : (Fin d → K) → G, ContinuousAt s 0 ∧ s 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : G), s (t x) = x) ∧
      (∀ᶠ x in 𝓝 (0 : Fin d → K), t (s x) = x) ∧
      AnalyticAt K (fun z : (Fin d → K) × (Fin d → K) => t (s z.1 + s z.2)) 0 ∧
      AnalyticAt K (fun x : Fin d → K => t (-s x)) 0 := by
  have hz : (t ∘ E) 0 = 0 := by rw [Function.comp_apply, hE0, ht0]
  obtain ⟨w,hw,hw0,hr,_,han⟩ := inverse_coordinates hz
    (strictFDerivAt_of_axes _ hg axes)
  obtain ⟨hs,hs0,hst,hts⟩ :=
    chart_inverse_of_composite E t w hE hE0 ht ht0 hinj hw hw0 hr
  exact ⟨E ∘ w, hs, hs0, hst, hts, expLaw_add (E := E) (w := w) (t := t) hadd hg (han hg) hw0,
    expLaw_neg (E := E) (w := w) (t := t) hadd hE0 hg (han hg) hw0⟩

end Q484.Geometry

