import Mathlib

namespace Q473Plus.Exact
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [ZeroDimensionalSpace G] {p : ℕ} [Fact p.Prime]

theorem compactGeneration (limit : ∀ x : G, Tendsto (fun n : ℕ => x^(p^n)) atTop (𝓝 1))
    (H : Subgroup G) (closed : IsClosed (H : Set G))
    (gen : ∀ x : G, ∃ y ∈ H, ∃ z : G, y⁻¹*x = z^p) : H = ⊤ := by
  apply top_unique
  intro x _
  by_contra hx
  let W := {g : G | x * g⁻¹ ∉ H}
  have op : IsOpen W := closed.isOpen_compl.preimage (continuous_const.mul continuous_inv)
  have one : 1 ∈ W := by simpa [W] using hx
  obtain ⟨N,hn⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op one
  let P : Subgroup G := N.toSubgroup
  haveI : P.Normal := N.isNormal'
  haveI : Finite (G ⧸ P) := P.quotient_finite_of_isOpen N.isOpen
  let q := QuotientGroup.mk' P
  have hp : IsPGroup p (G ⧸ P) := by
    intro a
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective P a
    obtain ⟨n,h⟩ := ((limit g).eventually (N.isOpen.mem_nhds N.one_mem)).exists
    refine ⟨n,?_⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr h
  have ne : H.map q ≠ ⊤ := by
    intro he
    obtain ⟨y,hy,eq⟩ := (show q x ∈ H.map q by rw [he]; exact Subgroup.mem_top _)
    have hm : y⁻¹*x ∈ P := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (y⁻¹*x) = 1
      rw [map_mul,map_inv,eq,inv_mul_cancel]
    have h : x * (y⁻¹*x)⁻¹ ∉ H := hn hm
    exact h (by simpa using hy)
  obtain ⟨M,hM,le⟩ := (eq_top_or_exists_le_coatom (H.map q)).resolve_left ne
  haveI : Group.IsNilpotent (G ⧸ P) := hp.isNilpotent
  have normal : ∀ T : Subgroup (G ⧸ P), IsCoatom T → T.Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := G ⧸ P)).out 1 3 rfl rfl).mp hp.isNilpotent
  haveI : M.Normal := normal M hM
  have hi := hp.isCoatom_iff_index_eq_prime.mp hM
  apply hM.1
  apply top_unique
  intro a _
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective P a
  obtain ⟨y,hy,z,hz⟩ := gen g
  have h := M.pow_index_mem (q z)
  rw [hi,← map_pow,← hz,map_mul,map_inv] at h
  change q g ∈ M
  simpa using M.mul_mem (le (Subgroup.mem_map_of_mem _ hy)) h

end Q473Plus.Exact

