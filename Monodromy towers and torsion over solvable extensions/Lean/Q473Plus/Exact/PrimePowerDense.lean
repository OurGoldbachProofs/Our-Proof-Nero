import Q473Plus.Cad.Tower
import Q473Plus.Exact.FrattiniLog

namespace Q473Plus.Exact
open Set
variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]
    {p : ℕ} [Fact p.Prime]

theorem primePowerDense (π : ∀ j, G →* K j)
    (hp : ∀ j, IsPGroup p (K j)) (hs : ∀ j, Function.Surjective (π j))
    (hm : Antitone fun j => (π j).ker)
    (hc : ∀ j, IsClosed ((π j).ker : Set G))
    (hsep : ∀ x, (∀ j, π j x = 1) → x = 1)
    (H : Subgroup G) (hh : IsClosed (H : Set G))
    (gen : ∀ x : G, ∃ y ∈ H, ∃ z : G, y⁻¹*x = z^p) : H = ⊤ := by
  have all (j : ℕ) : H.map (π j) = ⊤ := by
    by_contra ne
    obtain ⟨M,hM,le⟩ := (eq_top_or_exists_le_coatom (H.map (π j))).resolve_left ne
    haveI : Group.IsNilpotent (K j) := (hp j).isNilpotent
    have normal : ∀ T : Subgroup (K j), IsCoatom T → T.Normal :=
      ((Group.isNilpotent_of_finite_tfae (G := K j)).out 1 3 rfl rfl).mp (hp j).isNilpotent
    haveI : M.Normal := normal M hM
    have hi := (hp j).isCoatom_iff_index_eq_prime.mp hM
    apply hM.1
    apply top_unique
    intro a _
    obtain ⟨x,rfl⟩ := hs j a
    obtain ⟨y,hy,z,hz⟩ := gen x
    have h := M.pow_index_mem (π j z)
    rw [hi,← map_pow,← hz,map_mul,map_inv] at h
    simpa using M.mul_mem (le (Subgroup.mem_map_of_mem _ hy)) h
  apply top_unique
  intro x _
  have ht := Q473Plus.Cad.thickening_inter H (fun j => (π j).ker) hh hc hm hsep
  change x ∈ (H : Set G)
  rw [← ht]
  refine mem_iInter.mpr fun j => ?_
  have hx : π j x ∈ H.map (π j) := by rw [all]; exact Subgroup.mem_top _
  obtain ⟨y,hy,hxy⟩ := hx
  refine ⟨y,hy,?_⟩
  change π j (y⁻¹*x) = 1
  rw [map_mul,map_inv,hxy,inv_mul_cancel]

end Q473Plus.Exact
