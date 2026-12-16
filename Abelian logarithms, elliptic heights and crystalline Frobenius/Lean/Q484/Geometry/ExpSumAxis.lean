import Q484.Geometry.ExpSum

namespace Q484.Geometry

variable {d : ℕ} {K G : Type*} [AddCommGroup K] [AddCommGroup G]

theorem expSum_single (c : Fin d → K → G) (h0 : ∀ i, c i 0 = 0)
    (i : Fin d) (x : K) : expSum c (Pi.single i x) = c i x := by
  unfold expSum
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, h0]
  · simp

theorem expSum_continuousAt_zero [TopologicalSpace K] [TopologicalSpace G]
    [ContinuousAdd G] (c : Fin d → K → G) (hc : ∀ i, ContinuousAt (c i) 0) :
    ContinuousAt (expSum c) 0 := by
  unfold expSum
  suffices ∀ s : Finset (Fin d),
      ContinuousAt (fun v : Fin d → K => ∑ i ∈ s, c i (v i)) 0 from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h : ContinuousAt (fun v : Fin d → K => c i (v i)) 0 := by
      have ht : ContinuousAt (fun v : Fin d → K => v i) 0 :=
        (continuous_apply i).continuousAt
      exact Filter.Tendsto.comp (hc i) ht
    exact h.add ih

end Q484.Geometry
