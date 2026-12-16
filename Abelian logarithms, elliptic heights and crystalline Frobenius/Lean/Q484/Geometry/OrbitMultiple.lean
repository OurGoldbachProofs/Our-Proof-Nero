import Q484.Geometry.ProjectedPieces

namespace Q484.Geometry

open Filter Topology

variable {G A : Type*} [AddCommGroup G] [TopologicalSpace G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- A finite cover by cosets suffices when only the forward orbit lies in a compact set. -/
theorem compact_orbit_positive_multiple (U : AddSubgroup A) (hu : IsOpen (U : Set A))
    (x : A) (C : Set A) (hC : IsCompact C) (hx : ∀ n : ℕ, n • x ∈ C) : ∃ n : ℕ, 0 < n ∧ n • x ∈ U := by
  classical
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover
    (fun a : A => (fun y : A => y - a) ⁻¹' (U : Set A))
    (fun a => hu.preimage (continuous_id.sub continuous_const))
    (by
      intro y _
      exact Set.mem_iUnion.mpr ⟨y, by simp⟩)
  have cover (n : ℕ) : ∃ a : ↥s, n • x - a.val ∈ U := by
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hs (hx n))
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

theorem projected_orbit_positive_multiple {K V : Type*} [NormedField K]
    [AddCommGroup V] [TopologicalSpace V] [Module K V] [ContinuousSMul K V]
    (p : ℕ) (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (ι : V →+ G) (hi : Continuous ι) (π : G →+ A) (hex : π.ker ≤ ι.range)
    (ho : IsOpenMap π) (U : AddSubgroup G) (hu : IsOpen (U : Set G))
    (x : G) (B : Set A) (hB : IsCompact B) (hx : ∀ n : ℕ, n • π x ∈ B) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ U := by
  obtain ⟨n, hn, h⟩ := compact_orbit_positive_multiple (U.map π) (ho _ hu) (π x) B hB hx
  obtain ⟨y, hy, hey⟩ := AddSubgroup.mem_map.mp h
  have hz : n • x - y ∈ π.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, hey, sub_self]
  obtain ⟨v, hv⟩ := hex hz
  have ht : Tendsto (fun k : ℕ => ι (((p : K)^k) • v)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hi.tendsto ((0 : K) • v)).comp
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).smul
        (tendsto_const_nhds (x := v)))
  obtain ⟨k, hk⟩ := (ht.eventually (hu.mem_nhds U.zero_mem)).exists
  have hm : p^k • (n • x - y) ∈ U := by
    rw [← hv, ← map_nsmul, ← Nat.cast_smul_eq_nsmul K, Nat.cast_pow]
    exact hk
  rw [smul_sub] at hm
  refine ⟨p^k*n, Nat.mul_pos (pow_pos hp k) hn, ?_⟩
  rw [mul_smul]
  simpa only [sub_add_cancel] using U.add_mem hm (U.nsmul_mem hy (p^k))

end Q484.Geometry

