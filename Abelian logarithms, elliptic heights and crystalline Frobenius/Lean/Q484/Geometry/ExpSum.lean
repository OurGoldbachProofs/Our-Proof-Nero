import Mathlib

namespace Q484.Geometry

open Filter Topology

variable {d : ℕ} {K G : Type*} [AddCommGroup K] [TopologicalSpace K]
  [IsTopologicalAddGroup K] [AddCommGroup G]

def expSum (c : Fin d → K → G) (v : Fin d → K) : G := ∑ i, c i (v i)

omit [TopologicalSpace K] [IsTopologicalAddGroup K] in
theorem expSum_zero (c : Fin d → K → G) (h0 : ∀ i, c i 0 = 0) :
    expSum c 0 = 0 := by
  simp [expSum, h0]

omit [IsTopologicalAddGroup K] in
theorem expSum_add (c : Fin d → K → G)
    (ha : ∀ i, ∀ᶠ z : K × K in 𝓝 0, c i (z.1 + z.2) = c i z.1 + c i z.2) :
    ∀ᶠ z : (Fin d → K) × (Fin d → K) in 𝓝 0,
      expSum c (z.1 + z.2) = expSum c z.1 + expSum c z.2 := by
  have h : ∀ᶠ z : (Fin d → K) × (Fin d → K) in 𝓝 0,
      ∀ i, c i (z.1 i + z.2 i) = c i (z.1 i) + c i (z.2 i) := by
    rw [Filter.eventually_all]
    intro i
    have ht : Continuous (fun z : (Fin d → K) × (Fin d → K) => (z.1 i, z.2 i)) :=
      ((continuous_apply i).comp continuous_fst).prodMk
        ((continuous_apply i).comp continuous_snd)
    exact (ht.tendsto 0).eventually (ha i)
  filter_upwards [h] with z hz
  unfold expSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hz i

theorem expSum_neg (c : Fin d → K → G) (h0 : ∀ i, c i 0 = 0)
    (ha : ∀ i, ∀ᶠ z : K × K in 𝓝 0, c i (z.1 + z.2) = c i z.1 + c i z.2) :
    ∀ᶠ v : Fin d → K in 𝓝 0, expSum c (-v) = -expSum c v := by
  have ht : Tendsto (fun v : Fin d → K => (v, -v)) (𝓝 0) (𝓝 0) := by
    change Tendsto _ _ (𝓝 ((0 : Fin d → K), (0 : Fin d → K)))
    simpa using (continuous_id.prodMk continuous_id.neg).tendsto (0 : Fin d → K)
  filter_upwards [ht.eventually (expSum_add c ha)] with v hv
  change expSum c (v + -v) = expSum c v + expSum c (-v) at hv
  rw [add_neg_cancel, expSum_zero c h0] at hv
  exact eq_neg_of_add_eq_zero_right hv.symm

end Q484.Geometry
