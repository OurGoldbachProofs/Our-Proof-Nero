import Mathlib

namespace Q484.Geometry

open Filter Topology

variable {G A : Type*} [AddCommGroup G] [TopologicalSpace G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [CompactSpace A]

/-- Compactness step of the local logarithm construction, manuscript line 207. -/
theorem compact_positive_multiple (U : AddSubgroup A) (hu : IsOpen (U : Set A))
    (x : A) : ∃ n : ℕ, 0 < n ∧ n • x ∈ U := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun a : A => (fun y : A => y - a) ⁻¹' (U : Set A))
    (fun a => hu.preimage (continuous_id.sub continuous_const))
    (by
      intro y _
      exact Set.mem_iUnion.mpr ⟨y, by simp⟩)
  have cover (n : ℕ) : ∃ a : ↥s, n • x - a.val ∈ U := by
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ (n • x)))
    obtain ⟨h, hh⟩ := Set.mem_iUnion.mp ha
    exact ⟨⟨a,h⟩, hh⟩
  choose f hf using cover
  obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have step (m n : ℕ) (hlt : m < n) (he : f m = f n) :
      ∃ k : ℕ, 0 < k ∧ k • x ∈ U := by
    have hm := hf m
    rw [he] at hm
    refine ⟨n-m, Nat.sub_pos_of_lt hlt, ?_⟩
    have hd : (n-m) • x = n • x - m • x := by
      rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hlt.le]
    rw [hd]
    simpa only [sub_sub_sub_cancel_right] using U.sub_mem (hf n) hm
  rcases lt_or_gt_of_ne hij with h | h
  · exact step i j h heq
  · exact step j i h heq.symm

omit [TopologicalSpace G] in
theorem extension_positive_multiple (π : G →+ A) (U : AddSubgroup G)
    (hu : IsOpen (π '' (U : Set G)))
    (hk : ∀ z ∈ π.ker, ∃ m : ℕ, 0 < m ∧ m • z ∈ U)
    (x : G) : ∃ n : ℕ, 0 < n ∧ n • x ∈ U := by
  obtain ⟨n, hn, h⟩ := compact_positive_multiple (U.map π) hu (π x)
  obtain ⟨y, hy, hey⟩ := AddSubgroup.mem_map.mp h
  obtain ⟨m, hm, hz⟩ := hk (n • x - y) (by
    rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, hey, sub_self])
  rw [smul_sub] at hz
  refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_smul]
  simpa only [sub_add_cancel] using U.add_mem hz (U.nsmul_mem hy m)

theorem vector_extension_positive_multiple {K V : Type*} [NormedField K]
    [AddCommGroup V] [TopologicalSpace V] [Module K V] [ContinuousSMul K V]
    (p : ℕ) (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (ι : V →+ G) (hi : Continuous ι) (π : G →+ A) (hex : π.ker ≤ ι.range)
    (ho : IsOpenMap π) (U : AddSubgroup G) (hu : IsOpen (U : Set G))
    (x : G) : ∃ n : ℕ, 0 < n ∧ n • x ∈ U := by
  refine extension_positive_multiple π U (ho _ hu) ?_ x
  intro z hz
  obtain ⟨v, rfl⟩ := hex hz
  have h : Tendsto (fun n : ℕ => ι (((p : K)^n) • v)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hi.tendsto ((0 : K) • v)).comp
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).smul
        (tendsto_const_nhds (x := v)))
  obtain ⟨n, hn⟩ := (h.eventually (hu.mem_nhds U.zero_mem)).exists
  refine ⟨p^n, pow_pos hp n, ?_⟩
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul K, Nat.cast_pow]
  exact hn

end Q484.Geometry
