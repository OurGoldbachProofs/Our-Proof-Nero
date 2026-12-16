import Q473Plus.Cad.Arithmetic
import Q473Plus.Cad.Index

open Filter Set

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]

/-- The rational specialization sequence produces covers of arbitrarily
large geometric degree. At each fixed level all sufficiently late section
images lift to that cover. -/
theorem section_tower (π : ∀ j, G →* K j)
    (hf : ∀ j y, IsClosed {x | π j x = y})
    (hker : Antitone (fun j => (π j).ker))
    (isolated : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index ≠ 0 →
      ∃ j, ∀ L : Subgroup G, IsClosed (L : Set G) → L.map (π j) = H.map (π j) → L = H)
    (D : Subgroup G) (hd : IsClosed (D : Set G))
    (L : ℕ → Subgroup G) (hc : ∀ i, IsClosed (L i : Set G))
    (hi : ∀ i, (L i).index = 0 ∨ i < (L i).index)
    (hs : ∀ i x, ∃ y ∈ L i, y⁻¹ * x ∈ D) :
    ∃ (φ : ℕ → ℕ) (T : ℕ → Subgroup G), StrictMono φ ∧ Antitone T ∧
      (∀ j, IsClosed (T j : Set G)) ∧
      (∀ j, (T j).FiniteIndex) ∧
      (∀ j, ∀ᶠ i in atTop, L (φ i) ≤ T j) ∧
      (∀ j, ∀ x : G, ∃ y ∈ T j, y⁻¹ * x ∈ D) ∧
      Tendsto (fun j => ((T j).comap D.subtype).index) atTop atTop := by
  obtain ⟨φ, H, hφ, _, hinf, he, hl⟩ := escaping_subsequence π hf isolated L hc hi
  have hsH := limit_surjective π hf D hd (fun i => L (φ i)) (fun i => hs (φ i)) H he hl
  let T (j : ℕ) := (H.map (π j)).comap (π j)
  have hm : Antitone T := by
    intro i j hij x hx
    obtain ⟨y, hy, hxy⟩ := (show π j x ∈ H.map (π j) from hx)
    have hk : y⁻¹ * x ∈ (π j).ker := by
      change π j (y⁻¹ * x) = 1
      rw [map_mul, map_inv, hxy, inv_mul_cancel]
    have heq : π i (y⁻¹ * x) = 1 := hker hij hk
    rw [map_mul, map_inv, inv_mul_eq_one] at heq
    exact ⟨y, hy, heq⟩
  refine ⟨φ, T, hφ, hm, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have ht : (T j : Set G) =
        ⋃ b ∈ (H.map (π j) : Set (K j)), {z | π j z = b} := by
      ext z
      simp [T, eq_comm]
    rw [ht]
    exact (Set.toFinite _).isClosed_biUnion fun b _ => hf j b
  · intro j
    unfold T
    infer_instance
  · intro j
    filter_upwards [he j] with i him
    intro x hx
    change π j x ∈ H.map (π j)
    rw [← him]
    exact Subgroup.mem_map_of_mem _ hx
  · intro j x
    obtain ⟨y, hy, hdy⟩ := hsH x
    exact ⟨y, Subgroup.mem_map_of_mem (π j) hy, hdy⟩
  · haveI : ∀ j, ((T j).comap D.subtype).FiniteIndex := by
      intro j
      unfold T
      infer_instance
    exact geometric_index_growth D H hsH hinf T hm hl

end Q473Plus.Cad
