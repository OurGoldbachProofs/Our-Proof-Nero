import Q473Plus.Cad.OpenImages
import Q473Plus.Cad.Tower

open Set

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]

/-- A proper closed subgroup of a pro-p group is contained in an open
subgroup of index p. Only a separating descending tower is used. -/
theorem proper_in_prime_index {p : ℕ} [Fact p.Prime] (π : ∀ j, G →* K j)
    (hp : ∀ j, IsPGroup p (K j)) (hs : ∀ j, Function.Surjective (π j))
    (ho : ∀ j y, IsOpen {x | π j x = y})
    (hm : Antitone fun j => (π j).ker)
    (hc : ∀ j, IsClosed ((π j).ker : Set G))
    (hsep : ∀ x, (∀ j, π j x = 1) → x = 1)
    (H : Subgroup G) (hh : IsClosed (H : Set G)) (hne : H ≠ ⊤) :
    ∃ M : Subgroup G, IsOpen (M : Set G) ∧ M.index = p ∧ H ≤ M := by
  have hex : ∃ j, H.map (π j) ≠ ⊤ := by
    by_contra! he
    apply hne
    apply top_unique
    intro x _
    have ht := thickening_inter H (fun j => (π j).ker) hh hc hm hsep
    change x ∈ (H : Set G)
    rw [← ht]
    refine mem_iInter.mpr fun j => ?_
    have hx : π j x ∈ H.map (π j) := by rw [he]; exact Subgroup.mem_top _
    obtain ⟨y, hy, hxy⟩ := hx
    refine ⟨y, hy, ?_⟩
    change π j (y⁻¹ * x) = 1
    rw [map_mul, map_inv, hxy, inv_mul_cancel]
  obtain ⟨j, hj⟩ := hex
  obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom (H.map (π j))).resolve_left hj
  haveI : Group.IsNilpotent (K j) := (hp j).isNilpotent
  refine ⟨M.comap (π j), ?_, ?_, fun x hx => hle (Subgroup.mem_map_of_mem _ hx)⟩
  · have he : (M.comap (π j) : Set G) = ⋃ y ∈ (M : Set (K j)), {x | π j x = y} := by
      ext x
      simp
    rw [he]
    exact isOpen_iUnion fun y => isOpen_iUnion fun _ => ho j y
  · rw [Subgroup.index_comap_of_surjective M (hs j)]
    exact (hp j).isCoatom_iff_index_eq_prime.mp hM

/-- The intersection of the finitely many index-p open subgroups is
open and detects generation by any closed subgroup. -/
theorem prime_generator_test {p : ℕ} [Fact p.Prime] (S : Finset G)
    (hd : Dense (Subgroup.closure (S : Set G) : Set G))
    (hmax : ∀ H : Subgroup G, IsClosed (H : Set G) → H ≠ ⊤ →
      ∃ M : Subgroup G, IsOpen (M : Set G) ∧ M.index = p ∧ H ≤ M) :
    ∃ D : Subgroup G, IsOpen (D : Set G) ∧
      ∀ J : Subgroup G, IsClosed (J : Set G) →
      (∀ x : G, ∃ y ∈ J, y⁻¹ * x ∈ D) → J = ⊤ := by
  let I := {M : Subgroup G // IsOpen (M : Set G) ∧ M.index = p}
  haveI : Finite I := finite_open_of_index S hd p (Fact.out : p.Prime).ne_zero
  let D := ⨅ M : I, M.val
  refine ⟨D, ?_, ?_⟩
  · have he : (D : Set G) = ⋂ M : I, (M.val : Set G) := by
      ext x
      simp [D, Subgroup.mem_iInf]
    rw [he]
    exact isOpen_iInter_of_finite fun M => M.property.1
  · intro J hJ hsurj
    by_contra h
    obtain ⟨M, ho, hi, hle⟩ := hmax J hJ h
    have hDm : D ≤ M := iInf_le (fun A : I => A.val) ⟨M, ho, hi⟩
    have he : M = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨y, hy, hxy⟩ := hsurj x
      simpa using M.mul_mem (hle hy) (hDm hxy)
    rw [he, Subgroup.index_top] at hi
    exact (Fact.out : p.Prime).ne_one hi.symm

end Q473Plus.Cad
