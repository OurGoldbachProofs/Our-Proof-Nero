import Mathlib

namespace Q484.Tensor
open scoped Classical

variable {X I : Type*}

theorem probe_gather (s : Finset X) (o : X) (d m : X → X → ℝ)
    (α : X → ℝ) (value : ℝ)
    (short : ∀ x ∈ insert o s, ∀ y ∈ insert o s, m x y ≤ d x y)
    (ha : ∀ x ∈ s, 0 ≤ α x)
    (hv : value ≤ ∑ x ∈ s, m x o * α x) :
    value ≤ ∑ x ∈ s, d x o * α x := by
  refine hv.trans (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (ha x hx))
  exact short x (Finset.mem_insert_of_mem hx) o (Finset.mem_insert_self _ _)

theorem probe_card_nonneg (D : Type*) [Fintype D] :
    0 ≤ Real.logb 2 (Fintype.card D) := by
  rw [Real.logb]
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  by_cases h : Fintype.card D = 0
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

theorem probe_gather_coarse (s : Finset X) (o : X) (d : X → X → ℝ)
    (admissible : Finset X → I → Prop) (m : I → X → X → ℝ)
    (value : I → ℝ) (D : X → Type*) [∀ x, Fintype (D x)]
    (short : ∀ t f, admissible t f → ∀ x ∈ t, ∀ y ∈ t, m f x y ≤ d x y)
    (gather : ∀ t, insert o s ⊆ t → ∀ f, admissible t f →
      value f ≤ ∑ x ∈ s, m f x o * Real.logb 2 (Fintype.card (D x))) :
    ∀ t, insert o s ⊆ t → ∀ f, admissible t f →
      value f ≤ ∑ x ∈ s, d x o * Real.logb 2 (Fintype.card (D x)) := by
  intro t ht f hf
  exact probe_gather s o d (m f) (fun x => Real.logb 2 (Fintype.card (D x))) (value f)
    (fun x hx y hy => short t f hf x (ht hx) y (ht hy))
    (fun x _ => probe_card_nonneg (D x)) (gather t ht f hf)

end Q484.Tensor
