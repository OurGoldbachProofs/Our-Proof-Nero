import Q484.Spectral.ImageTarget
import Q484.Tensor.ProbeGather

namespace Q484.Tensor
open Q484.Spectral Real Filter Topology
noncomputable section
open scoped Classical

variable {α : Type*} (T : α → ImageTarget) (a : α → ℝ)
    (p : ∀ i, ℝ × ℝ → (T i).Y) (U : Ultrafilter α)

def probePriceLimit : ProbeGlobalCost :=
  fun S _ x D _ V => limUnder (U : Filter α) (fun i => a i * (T i).cost S (p i ∘ x) D V)

theorem probePriceLimit_tendsto (ha : ∀ i, 0 < a i)
    (short : ∀ i x y, a i * (T i).dist (p i x) (p i y) ≤ cartesianLength x y)
    (ordinary : ∀ i, (T i).ordinary)
    (S : Type) [Fintype S] (x : S → ℝ × ℝ) (D : S → Type) [∀ j, Fintype (D j)]
    (V : (∀ j, D j) → ℂ) :
    Tendsto (fun i => a i * (T i).cost S (p i ∘ x) D V) (U : Filter α)
      (𝓝 (probePriceLimit T a p U S x D V)) := by
  let f := fun i => a i * (T i).cost S (p i ∘ x) D V
  suffices h : ∃ b, Tendsto f (U : Filter α) (𝓝 b) by
    obtain ⟨b,hb⟩ := h
    change Tendsto f (U : Filter α) (𝓝 (limUnder (U : Filter α) f))
    rw [hb.limUnder_eq]
    exact hb
  by_cases hv : V = 0
  · subst V
    refine ⟨0, tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)⟩
    simp only [f, (ordinary i).zero, mul_zero]
  let loss := fun y z : S → ℝ × ℝ =>
    ∑ j, cartesianLength (y j) (z j) * (log (Fintype.card (D j)) / log 2)
  have move (i : α) (y z : S → ℝ × ℝ) :
      a i * (T i).cost S (p i ∘ z) D V ≤
        a i * (T i).cost S (p i ∘ y) D V + loss y z := by
    refine (mul_le_mul_of_nonneg_left
      ((ordinary i).transport S (p i ∘ y) (p i ∘ z) D V hv) (ha i).le).trans ?_
    rw [mul_add, Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (short i (y j) (z j)) (probe_card_nonneg (D j))
  have hm : Set.Icc (-(loss x 0)) (loss 0 x) ∈ U.map f := by
    change ∀ᶠ i in (U : Filter α), f i ∈ Set.Icc (-(loss x 0)) (loss 0 x)
    refine Eventually.of_forall fun i => ?_
    have hz : (T i).cost S (p i ∘ (0 : S → ℝ × ℝ)) D V = 0 :=
      (ordinary i).collapse S (p i 0) D V hv
    have hlo := move i x 0
    have hhi := move i 0 x
    rw [hz, mul_zero] at hlo hhi
    constructor
    · dsimp only [f]
      linarith only [hlo]
    · rw [zero_add] at hhi
      exact hhi
  obtain ⟨b,_,hb⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨b,hb⟩

end
end Q484.Tensor
