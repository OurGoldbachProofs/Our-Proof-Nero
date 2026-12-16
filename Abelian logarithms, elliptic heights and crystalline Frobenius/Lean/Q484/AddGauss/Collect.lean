import Mathlib

open Filter Topology
namespace Q484.AddGauss

theorem collect_axes {K G : Type*} [NormedField K] [AddCommGroup G] {d : ℕ}
    (e : (Fin d → K) → G) (hzero : e 0 = 0)
    (hadd : ∀ᶠ z in 𝓝 (0 : (Fin d → K) × (Fin d → K)), e (z.1 + z.2) = e z.1 + e z.2) :
    ∀ᶠ z in 𝓝 (0 : Fin d → K), e z = ∑ i, e (Pi.single i (z i)) := by
  let axis (i : Fin d) (z : Fin d → K) : Fin d → K := Pi.single i (z i)
  have hc (i : Fin d) : Continuous (axis i) := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j
      simpa [axis] using (continuous_apply i : Continuous (fun z : Fin d → K => z i))
    · simp [axis, Pi.single_eq_of_ne h]
      exact continuous_const
  have hs (s : Finset (Fin d)) : ∀ᶠ z in 𝓝 (0 : Fin d → K),
      e (∑ i ∈ s, axis i z) = ∑ i ∈ s, e (axis i z) := by
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | @insert i s hi ih =>
      have ht : Tendsto (fun z => (axis i z, ∑ j ∈ s, axis j z))
          (𝓝 (0 : Fin d → K)) (𝓝 0) := by
        have c : Continuous (fun z => (axis i z, ∑ j ∈ s, axis j z)) :=
          (hc i).prodMk (continuous_finsetSum _ (fun j _ => hc j))
        have h0 : (axis i 0, ∑ j ∈ s, axis j 0) = (0 : (Fin d → K) × (Fin d → K)) := by
          ext <;> simp [axis]
        rw [← h0]
        exact c.tendsto (0 : Fin d → K)
      filter_upwards [ht.eventually hadd, ih] with z hz h
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← h]
      exact hz
  filter_upwards [hs Finset.univ] with z hz
  have he : ∑ i, axis i z = z := by
    funext j
    simp [Finset.sum_apply, axis, Pi.single_apply]
  rw [he] at hz
  exact hz

end Q484.AddGauss
