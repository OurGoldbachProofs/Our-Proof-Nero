import Q484.Spectral.Cost
import Q484.Spectral.Obstruction

namespace Q484.Tensor
open Filter

-- §13. Each sample may have its own chain, dimensions and error.
-- Interpolation costs are paid once, independently of the maximizing sample.
theorem uniform_chain_bound {J I : Type*} (nodes : Finset J) (hn : nodes.Nonempty)
    (edges : J → Finset I) (cost u len : J → I → ℝ)
    (C H ε : J → ℝ) (scale data ideal γ δ t overhead z : ℝ)
    (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (hstep : ∀ j ∈ nodes, ∀ i ∈ edges j,
      cost j i ≤ u j i * C j + len j i * H j + len j i * ε j)
    (hu : ∀ j ∈ nodes, ∑ i ∈ edges j, u j i = 1)
    (hlen : ∀ j ∈ nodes, ∑ i ∈ edges j, len j i = 1 + 2 * γ)
    (hdim : ∀ j ∈ nodes, C j + H j ≤ scale + data + ε j)
    (hgap : ∀ j ∈ nodes, 1 ≤ scale - 2 * H j)
    (hideal : (1 + γ) * scale + data - δ ≤ ideal)
    (hslack : ∀ j ∈ nodes, ε j + (1 + 2 * γ) * ε j + δ ≤ γ / 2)
    (hint : z ≤ t * nodes.sup' hn (fun j => ∑ i ∈ edges j, cost j i) + overhead) :
    z ≤ t * ideal - t * γ / 2 + overhead := by
  have hs : nodes.sup' hn (fun j => ∑ i ∈ edges j, cost j i) ≤ ideal - γ / 2 := by
    refine Finset.sup'_le hn _ fun j hj => ?_
    exact Q484.Spectral.chainCostSaving (edges j) (cost j) (u j) (len j)
      (C j) (H j) γ (ε j) (hstep j hj) (hu j hj) (hlen j hj)
      scale data ideal δ hγ (hdim j hj) (hgap j hj) hideal (hslack j hj)
  linarith only [hint, mul_le_mul_of_nonneg_left hs ht]

-- The loss and overhead may be nonconstant. Compare both to the actual
-- saving, so no choice of an absolute implicit constant is required.
theorem no_uniform_sequence {ι : Type*} {l : Filter ι} [l.NeBot]
    (w z ρ A B C t γ : ι → ℝ)
    (hpos : ∀ᶠ i in l, 0 < t i * γ i)
    (hupper : ∀ᶠ i in l, z i ≤ w i - t i * γ i / 2 + C i)
    (hatg : ∀ᶠ i in l, (1 - ρ i) * w i - z i ≤ ρ i * A i + B i)
    (herr : Tendsto (fun i => ρ i * (w i + A i) / (t i * γ i)) l (nhds 0))
    (hover : Tendsto (fun i => (B i + C i) / (t i * γ i)) l (nhds 0)) : False := by
  have h := (herr.add hover).eventually
    (gt_mem_nhds (show (0 : ℝ) + 0 < 1 / 2 by norm_num))
  obtain ⟨i, hp, hu, ha, hs⟩ := (hpos.and (hupper.and (hatg.and h))).exists
  change ρ i * (w i + A i) / (t i * γ i) + (B i + C i) / (t i * γ i) < 1 / 2 at hs
  rw [← add_div, div_lt_iff₀ hp] at hs
  exact Q484.Spectral.obstruction _ _ _ _ _ _ _ _ hu ha (by linarith only [hs])

-- Index types and numbers of samples and edges are allowed to grow.
theorem moving_chain_obstruction {ι : Type*} {l : Filter ι} [l.NeBot]
    {J I : ι → Type*}
    (nodes : ∀ a, Finset (J a)) (hn : ∀ a, (nodes a).Nonempty)
    (edges : ∀ a, J a → Finset (I a)) (cost u len : ∀ a, J a → I a → ℝ)
    (C H ε : ∀ a, J a → ℝ) (scale data ideal γ δ t overhead z ρ A B : ι → ℝ)
    (ht : ∀ᶠ a in l, 0 < t a) (hγ : ∀ᶠ a in l, 0 < γ a)
    (hstep : ∀ᶠ a in l, ∀ j ∈ nodes a, ∀ i ∈ edges a j,
      cost a j i ≤ u a j i * C a j + len a j i * H a j + len a j i * ε a j)
    (hu : ∀ᶠ a in l, ∀ j ∈ nodes a, ∑ i ∈ edges a j, u a j i = 1)
    (hlen : ∀ᶠ a in l, ∀ j ∈ nodes a, ∑ i ∈ edges a j, len a j i = 1 + 2 * γ a)
    (hdim : ∀ᶠ a in l, ∀ j ∈ nodes a, C a j + H a j ≤ scale a + data a + ε a j)
    (hgap : ∀ᶠ a in l, ∀ j ∈ nodes a, 1 ≤ scale a - 2 * H a j)
    (hideal : ∀ᶠ a in l, (1 + γ a) * scale a + data a - δ a ≤ ideal a)
    (hslack : ∀ᶠ a in l, ∀ j ∈ nodes a,
      ε a j + (1 + 2 * γ a) * ε a j + δ a ≤ γ a / 2)
    (hint : ∀ᶠ a in l, z a ≤ t a * (nodes a).sup' (hn a)
      (fun j => ∑ i ∈ edges a j, cost a j i) + overhead a)
    (hatg : ∀ᶠ a in l, (1 - ρ a) * (t a * ideal a) - z a ≤ ρ a * A a + B a)
    (herr : Tendsto (fun a => ρ a * (t a * ideal a + A a) / (t a * γ a)) l (nhds 0))
    (hover : Tendsto (fun a => (B a + overhead a) / (t a * γ a)) l (nhds 0)) : False := by
  refine no_uniform_sequence (fun a => t a * ideal a) z ρ A B overhead t γ ?_ ?_
    hatg herr hover
  · filter_upwards [ht, hγ] with a ht' hg using mul_pos ht' hg
  · filter_upwards [ht, hγ, hstep, hu, hlen, hdim, hgap, hideal, hslack, hint] with
      a ht' hg hs hu' hl hd hgap' hi he hi'
    exact uniform_chain_bound (nodes a) (hn a) (edges a) (cost a) (u a) (len a)
      (C a) (H a) (ε a) (scale a) (data a) (ideal a) (γ a) (δ a) (t a)
      (overhead a) (z a) ht'.le hg.le hs hu' hl hd hgap' hi he hi'

end Q484.Tensor
