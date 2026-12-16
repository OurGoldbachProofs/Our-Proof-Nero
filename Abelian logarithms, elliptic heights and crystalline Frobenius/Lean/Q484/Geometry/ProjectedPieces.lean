import Q484.Geometry.CompactPieces

namespace Q484.Geometry

open Filter Topology

variable {G A : Type*} [AddCommGroup G] [TopologicalSpace G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

theorem projected_piece_positive_multiple {K V : Type*} [NormedField K]
    [AddCommGroup V] [TopologicalSpace V] [Module K V] [ContinuousSMul K V]
    (p : ℕ) (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (ι : V →+ G) (hi : Continuous ι) (π : G →+ A) (hex : π.ker ≤ ι.range)
    (ho : IsOpenMap π) (U : AddSubgroup G) (hu : IsOpen (U : Set G))
    (x : G) (B : AddSubgroup A) (hB : IsCompact (B : Set A)) (hx : π x ∈ B) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ U := by
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB
  obtain ⟨n, hn, h⟩ := compact_image_positive_multiple B.subtype continuous_subtype_val
    (U.map π) (ho _ hu) (π x) ⟨⟨π x, hx⟩, rfl⟩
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
