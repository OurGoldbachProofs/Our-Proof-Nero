import Q484.Tensor.WordMap
import Q484.Smooth.ChainError

namespace Q484.Tensor
open Q484.Smooth

variable {I J W U : Type*} [Fintype I] [DecidableEq I]

private theorem wordApproxSum (s : Finset W) (c : ℂ) (f g : W → ℂ) (r e : W → ℝ)
    (h : ∀ k ∈ s, entryApprox (r k) (e k) (f k) (g k)) :
    entryApprox (‖c‖ + ∑ k ∈ s, r k) (∑ k ∈ s, e k)
      (c + ∑ k ∈ s, f k) (c + ∑ k ∈ s, g k) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k hk => (h k hk).1))),
    (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k hk => (h k hk).2.1))), ?_⟩
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => (h k hk).2.2)

/-- Uniform entry bounds for a weighted word array. The fixed correction
appears only in the size bound. Terminal factors can vary with the word. -/
theorem weightedWords_entryApprox (s : Finset W) (w : W → ℂ) (c : Matrix I J ℂ)
    (letters : W → List U) (A D : U → Matrix I I ℂ) (E F : W → Matrix I J ℂ)
    {B δ R ε : ℝ}
    (ha : ∀ u i j, entryApprox B δ (A u i j) (D u i j))
    (he : ∀ k ∈ s, ∀ i j, entryApprox B δ (E k i j) (F k i j))
    (hr : ∀ i j, ‖c i j‖ + (∑ k ∈ s, ‖w k‖ * ((Fintype.card I : ℝ) ^
      (letters k).length * B ^ ((letters k).length + 1))) ≤ R)
    (herr : (∑ k ∈ s, ‖w k‖ * ((Fintype.card I : ℝ) ^ (letters k).length *
      ((letters k).length + 1 : ℕ) * B ^ (letters k).length * δ)) ≤ ε) (i : I) (j : J) :
    entryApprox R ε (weightedWords s w c letters A E i j)
      (weightedWords s w c letters D F i j) := by
  have chain (l : List U) : List.Forall₂ (fun X Y : Matrix I I ℂ =>
      ∀ a b, entryApprox B δ (X a b) (Y a b)) (l.map A) (l.map D) := by
    induction l with
    | nil => exact .nil
    | cons u l ih => exact .cons (ha u) ih
  have h := wordApproxSum s (c i j)
    (fun k => w k * (((letters k).map A).prod * E k) i j)
    (fun k => w k * (((letters k).map D).prod * F k) i j)
    (fun k => ‖w k‖ * ((Fintype.card I : ℝ) ^ (letters k).length *
       B ^ ((letters k).length + 1)))
    (fun k => ‖w k‖ * ((Fintype.card I : ℝ) ^ (letters k).length *
       ((letters k).length + 1 : ℕ) * B ^ (letters k).length * δ)) (by
      intro k hk
      have hw : entryApprox ‖w k‖ 0 (w k) (w k) := ⟨le_rfl, le_rfl, by simp⟩
      simpa only [List.length_map, zero_mul, add_zero] using
        hw.mul (roundedChain _ _ _ _ B δ (chain (letters k)) (he k hk) i j))
  exact ⟨h.1.trans (hr i j), h.2.1.trans (hr i j), h.2.2.trans herr⟩

end Q484.Tensor
