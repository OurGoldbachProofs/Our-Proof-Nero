import Q484.Stopping.ComplementProbability
import Q484.Stopping.LinearMovement

namespace Q484.Stopping
open scoped Classical
open Finset

variable {I G : Type} [Fintype I] [DecidableEq I] [Group G] [Fintype G]
    {K V : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)] [∀ i, Finite (V i)]
    [∀ i, FiniteDimensional (K i) (V i)]
    (W B : ∀ i, Submodule (K i) (V i)) [∀ i, Fintype (B i →ₗ[K i] W i)]
    (h : ∀ i, IsCompl (W i) (B i)) (ρ : ∀ i, G →* (V i ≃ₗ[K i] V i))

def complementEvent (r : ℕ) (g : G) (z : ∀ i, B i →ₗ[K i] W i) : Prop :=
  r ≤ (univ.filter fun i => ∃ v : W i, v ≠ 0 ∧
    v.val ∈ (pulledGraph (h i) (z i)).map (ρ i g).toLinearMap).card

def movesAt (g : G) (i : I) : Prop := (W i).map (ρ i g).toLinearMap ≠ W i

theorem moving_tests (t : Finset I) (hne : t.Nonempty)
    (ht : Fintype.card I ≤ 2 * t.card)
    (hm : ∀ i ∈ t, ∃ g : G, movesAt W ρ g i)
    {r k : ℕ} {b x c a D : ℝ} (size : 8 * (r * k) ≤ Fintype.card I)
    (low : ∀ i, b ≤ 1 / (Fintype.card (K i) : ℝ))
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hx : x ≤ k * b)
    (budget : c * D ^ (-a / 2) ≤ (x / 2) ^ r) :
    ∃ u : Finset I, u.Nonempty ∧
      (∀ i ∈ u, (univ : Finset G).card ≤ 2 * (univ.filter (fun g => movesAt W ρ g i)).card) ∧
      (∀ g ∈ (univ : Finset G), u.card ≤ 4 * (u.filter (movesAt W ρ g)).card →
        successThreshold c a D (Fintype.card (∀ i, B i →ₗ[K i] W i)) ≤
          (univ.filter (complementEvent W B h ρ r g)).card) := by
  refine ⟨t,hne,?_,?_⟩
  · intro i hi
    have hhalf := linear_half_move (W i) (ρ i) (hm i hi)
    refine hhalf.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro g hg
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2⟩
  intro g _ hg
  have hsize : r * k ≤ (t.filter (movesAt W ρ g)).card := by omega
  have hcount := complement_threshold W B h (fun i => ρ i g) (t.filter (movesAt W ρ g))
    (fun i hi => (mem_filter.mp hi).2) hsize (fun i _ => low i) h0 h1 hx budget
  refine hcount.trans (card_le_card ?_)
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  unfold complementEvent
  exact (mem_filter.mp hz).2.trans (card_le_card (filter_subset_filter _ (subset_univ _)))

end Q484.Stopping
