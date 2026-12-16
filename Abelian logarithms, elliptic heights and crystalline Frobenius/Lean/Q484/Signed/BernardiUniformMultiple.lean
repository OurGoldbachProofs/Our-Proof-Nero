import Q484.Height.BernardiHeightMap

namespace Q484.Signed
open Filter Topology Q484.Height

theorem bernardi_uniform_multiple {G M K : Type*} [AddCommGroup G] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M] [Field K] [CharZero K]
    (loc : G →+ M) (b h : G → K) (hh : BernardiNormalized b h)
    (P : G → Prop) (near : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 → P A) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ A : G,
      b (m • A) = (m : K)^2 * h A ∧ (m • A ≠ 0 → P (m • A)) := by
  obtain ⟨U,hu,H⟩ := bernardi_neighborhood loc near
  let : (U.comap loc).FiniteIndex := bernardi_comap_finiteIndex loc U hu
  obtain ⟨n,hn,mem⟩ := common_local_multiple (A := fun _ : Unit => G) (fun _ => U.comap loc)
  obtain ⟨quad,r,hr,val⟩ := hh
  refine ⟨r*n,Nat.mul_pos hr hn,?_⟩
  rintro m ⟨k,rfl⟩ A
  constructor
  · have hval := val ((n*k) • A)
    rw [bernardi_quad_nsmul h quad,← mul_smul,eq_div_iff (pow_ne_zero 2
      (Nat.cast_ne_zero.mpr hr.ne' : (r : K) ≠ 0))] at hval
    rw [Nat.mul_assoc, ← hval]
    simp only [Nat.cast_mul]
    ring
  · apply H
    rw [mul_smul,mul_smul,map_nsmul]
    exact U.nsmul_mem (show loc (n • (k • A)) ∈ U from mem () (k • A)) r

end Q484.Signed
