import Mathlib

namespace Q484.Local

theorem analyticAtFinPi {K E : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E] {d : ℕ}
    {f : E → Fin d → K}
    (h : ∀ i, AnalyticAt K (fun z => f z i) 0) :
    AnalyticAt K f 0 := by
  let basis := fun i : Fin d => (Pi.single i (1 : K) : Fin d → K)
  have hs (s : Finset (Fin d)) :
      AnalyticAt K (fun z => ∑ i ∈ s, f z i • basis i) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact analyticAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hb : AnalyticAt K (fun _ : E => basis i) 0 := analyticAt_const
      exact ((h i).smul hb).add ih
  have he : (fun z => ∑ i : Fin d, f z i • basis i) = f := by
    funext z j
    simp [Finset.sum_apply, basis, Pi.single_apply]
  have hu := hs Finset.univ
  rw [he] at hu
  exact hu

end Q484.Local
