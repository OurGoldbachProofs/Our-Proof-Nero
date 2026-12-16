import Mathlib
namespace Q484.PositiveSection
variable {X I J : Type*} [TopologicalSpace X] [Fintype I] [Fintype J]

theorem compact_bounds (K : J → Set X) (hk : ∀ j, IsCompact (K j))
    (g : J → I → X → ℂ) (hg : ∀ j i, ContinuousOn (g j i) (K j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j i x, x ∈ K j → ‖g j i x‖ ≤ C := by
  classical
  have h (j : J) (i : I) : ∃ b : ℝ, 0 ≤ b ∧ ∀ x ∈ K j, ‖g j i x‖ ≤ b := by
    obtain ⟨b, hb⟩ := (hk j).exists_bound_of_continuousOn (hg j i)
    exact ⟨max 0 b, le_max_left _ _, fun x hx => (hb x hx).trans (le_max_right _ _)⟩
  choose b hb using h
  refine ⟨∑ j, ∑ i, b j i, Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => (hb j i).1, ?_⟩
  intro j i x hx
  exact ((hb j i).2 x hx).trans ((Finset.single_le_sum
    (f := b j) (fun k _ => (hb j k).1) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun l => ∑ k, b l k)
      (fun l _ => Finset.sum_nonneg fun k _ => (hb l k).1) (Finset.mem_univ j)))

theorem pole_bounds (K : J → Set X) (hk : ∀ j, IsCompact (K j))
    (h : X → ℂ) (hh : ∀ x, ‖h x‖ ≤ 1) (l p : J → I → X → ℂ)
    (hl : ∀ j i, ContinuousOn (l j i) (K j))
    (hp : ∀ j i, ContinuousOn (p j i) (K j)) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j i x, x ∈ K j → h x ≠ 0 →
      ‖h x ^ d * (l j i x + p j i x / h x ^ d)‖ ≤ C := by
  obtain ⟨a, ha, hla⟩ := compact_bounds K hk l hl
  obtain ⟨b, hb, hpb⟩ := compact_bounds K hk p hp
  refine ⟨a + b, add_nonneg ha hb, ?_⟩
  intro j i x hx hn
  rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero d hn)]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hpb j i x hx))
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hh x))).trans
    (hla j i x hx)
end Q484.PositiveSection
