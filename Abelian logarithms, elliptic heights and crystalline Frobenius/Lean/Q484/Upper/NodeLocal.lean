import Mathlib

namespace Q484.Upper
open scoped NumberField Classical

variable (K : Type) [Field K] [NumberField K]

private theorem one_out (M : Ideal (𝓞 K)) (hM : M.IsMaximal) : (1 : 𝓞 K) ∉ M := by
  intro hone
  apply hM.ne_top
  apply top_unique
  intro w _
  simpa using M.mul_mem_left w hone

/-- The localization at each maximal ideal, inside the number field. -/
noncomputable def nodeRing (M : Ideal (𝓞 K)) : Subring K where
  carrier := {x | M.IsMaximal → ∃ u : 𝓞 K, u ∉ M ∧ ∃ y : 𝓞 K,
    algebraMap (𝓞 K) K u * x = algebraMap (𝓞 K) K y}
  zero_mem' := fun h => ⟨1, one_out K M h, 0, by simp⟩
  one_mem' := fun h => ⟨1, one_out K M h, 1, by simp⟩
  neg_mem' := by
    intro x hx h
    obtain ⟨u, hu, y, hy⟩ := hx h
    exact ⟨u, hu, -y, by rw [mul_neg, hy, map_neg]⟩
  add_mem' := by
    intro x z hx hz h
    obtain ⟨u, hu, y, hy⟩ := hx h
    obtain ⟨v, hv, w, hw⟩ := hz h
    refine ⟨u * v, fun hm => (h.isPrime.mem_or_mem hm).elim hu hv, v * y + u * w, ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← hy, ← hw]
    ring
  mul_mem' := by
    intro x z hx hz h
    obtain ⟨u, hu, y, hy⟩ := hx h
    obtain ⟨v, hv, w, hw⟩ := hz h
    refine ⟨u * v, fun hm => (h.isPrime.mem_or_mem hm).elim hu hv, y * w, ?_⟩
    rw [map_mul, map_mul, ← hy, ← hw]
    ring

theorem nodeRing_frac (M : Ideal (𝓞 K)) (hM : M.IsMaximal) (r : K)
    (hr : r ∈ nodeRing K M) :
    ∃ u : 𝓞 K, u ∉ M ∧ ∃ y : 𝓞 K,
      algebraMap (𝓞 K) K u * r = algebraMap (𝓞 K) K y := hr hM

theorem nodeRing_mem (M : Ideal (𝓞 K)) (y : 𝓞 K) :
    algebraMap (𝓞 K) K y ∈ nodeRing K M :=
  fun h => ⟨1, one_out K M h, y, by simp⟩

theorem nodeRing_loc (M : Ideal (𝓞 K)) (_hM : M.IsMaximal)
    (y u : 𝓞 K) (hu : u ∉ M) :
    algebraMap (𝓞 K) K y / algebraMap (𝓞 K) K u ∈ nodeRing K M := by
  have h : algebraMap (𝓞 K) K u ≠ 0 := by
    intro he
    have hz := IsFractionRing.injective (𝓞 K) K (he.trans (map_zero _).symm)
    exact hu (hz.symm ▸ M.zero_mem)
  intro _
  exact ⟨u, hu, y, mul_div_cancel₀ _ h⟩

end Q484.Upper
