import Q484.Smooth.ChainError
import Q484.Tensor.Comparison

namespace Q484.Compression
open Q484.Smooth

variable {I E S W : Type*} [Fintype I] [DecidableEq I] [Fintype E] [Fintype W]

noncomputable def slice (A : S → Matrix I I ℂ) (word : W → List S)
    (out : Matrix E I ℂ) (input : Matrix I E ℂ) (x : W × E × E) :=
  (out * ((word x.1).map A).prod * input) x.2.1 x.2.2

theorem slice_error (A B : S → Matrix I I ℂ) (word : W → List S)
    (out : Matrix E I ℂ) (input : Matrix I E ℂ) (R δ : ℝ)
    (h : ∀ s i j, entryApprox R δ (A s i j) (B s i j))
    (ho : ∀ i j, ‖out i j‖ ≤ R) (hi : ∀ i j, ‖input i j‖ ≤ R)
    (hd : 0 ≤ δ) (x : W × E × E) :
    ‖slice A word out input x - slice B word out input x‖ ≤
      (Fintype.card I : ℝ) * R *
      ((Fintype.card I : ℝ) ^ (word x.1).length *
        ((word x.1).length + 1 : ℕ) * R ^ (word x.1).length) * δ := by
  have hh (w : List S) :
      List.Forall₂ (fun X Y : Matrix I I ℂ => ∀ i j, entryApprox R δ (X i j) (Y i j))
        (w.map A) (w.map B) := by
    induction w with
    | nil => exact .nil
    | cons s w ih => exact .cons (h s) ih
  have hi' : ∀ i j, entryApprox R δ (input i j) (input i j) :=
    fun i j => ⟨hi i j,hi i j,by simpa using hd⟩
  have ho' (i j) : entryApprox R 0 (out i j) (out i j) :=
    ⟨ho i j,ho i j,by simp⟩
  have bound := entryApprox.sum (fun i => (ho' x.2.1 i).mul
    (roundedChain _ _ input input R δ (hh (word x.1)) hi' i x.2.2))
  unfold slice
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  refine bound.2.2.trans_eq ?_
  simp only [List.length_map, zero_mul, add_zero]
  ring

theorem frobenius_budget {X : Type*} [Fintype X] (f g : X → ℂ)
    (x y z loss C : ℝ) (hd : 0 ≤ x+y+z) (hc : 0 ≤ C)
    (h : ∀ i, ‖f i - g i‖ ≤ C * (x+y+z))
    (hcost : (Fintype.card X : ℝ) * C ≤ (2 : ℝ) ^ loss) :
    Real.sqrt (∑ i, ‖f i - g i‖ ^ 2) ≤ (x+y+z) * (2 : ℝ) ^ loss := by
  have hsum : ∑ i, ‖f i - g i‖ ^ 2 ≤
      (Fintype.card X : ℝ) * (C * (x+y+z)) ^ 2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
  have hcard : (Fintype.card X : ℝ) ≤ (Fintype.card X : ℝ)^2 := by
    exact_mod_cast (show Fintype.card X ≤ Fintype.card X ^ 2 by
      nlinarith [Nat.zero_le (Fintype.card X)])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost hd)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hsum.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans_eq (by ring)

end Q484.Compression
