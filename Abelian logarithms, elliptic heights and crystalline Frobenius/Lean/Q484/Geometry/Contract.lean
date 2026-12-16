import Mathlib

namespace Q484.Geometry
open Filter Topology

variable {G K V : Type*} [AddCommGroup G] [TopologicalSpace G]
  [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]

theorem contract_of_localLog (p : ℕ) (hc : ‖(p : K)‖ < 1)
    (U : AddSubgroup G) (L : U →+ V) (E : V → G)
    (hE : ContinuousAt E 0) (hz : E 0 = 0) (hinv : ∀ y : U, E (L y) = y)
    (cover : ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x ∈ U) :
    ∀ x : G, ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m →
      Tendsto (fun k : ℕ => (p^k) • ((m*n) • x)) atTop (𝓝 (0 : G)) := by
  intro x
  obtain ⟨n, hn, hu⟩ := cover x
  refine ⟨n, hn, ?_⟩
  intro m _
  let y : U := ⟨(m*n) • x, by rw [mul_smul]; exact U.nsmul_mem hu m⟩
  have ht : Tendsto (fun k : ℕ => ((p : K)^k) • L y) atTop (𝓝 (0 : V)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).smul
      (tendsto_const_nhds (x := L y))
  have h := hE.tendsto.comp ht
  rw [hz] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  change E (((p : K)^k) • L y) = _
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← map_nsmul, hinv]
  rfl

theorem adapted_of_contract (p : ℕ)
    (contract : ∀ x : G, ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m →
      Tendsto (fun k : ℕ => (p^k) • ((m*n) • x)) atTop (𝓝 (0 : G)))
    (P : G → Prop) (h : ∀ᶠ y in 𝓝 (0 : G), P y) :
    ∀ x : G, ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m →
      ∀ᶠ k : ℕ in atTop, P ((p^k) • ((m*n) • x)) := by
  intro x
  obtain ⟨n, hn, ht⟩ := contract x
  exact ⟨n, hn, fun m hm => (ht m hm).eventually h⟩

end Q484.Geometry
