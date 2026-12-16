import Mathlib

namespace Q484.Tensor
noncomputable section
open scoped Classical

variable {X : Type}

def probeWeight (s : Finset X) (n : ℕ) (d : X → X → ℝ) : ℝ :=
  (n : ℝ) * ∑ x ∈ s, ∑ y ∈ s, d x y

theorem probe_gap (s : Finset X) (n : ℕ) (d m : X → X → ℝ)
    (hm : ∀ x ∈ s, ∀ y ∈ s, m x y ≤ d x y) :
    probeWeight s n m ≤ probeWeight s n d ∧
    ∀ x ∈ s, ∀ y ∈ s, (n : ℝ) * (d x y - m x y) ≤
      probeWeight s n d - probeWeight s n m := by
  unfold probeWeight
  constructor
  · exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x hx => Finset.sum_le_sum (hm x hx)) (by positivity)
  intro x hx y hy
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ j ∈ s, (d x j - m x j) :=
      Finset.single_le_sum (fun j hj => sub_nonneg.mpr (hm x hx j hj)) hy
    _ ≤ _ := Finset.single_le_sum (fun i hi =>
      Finset.sum_nonneg fun j hj => sub_nonneg.mpr (hm i hi j hj)) hx

abbrev ProbeWire (s : Finset X) (n : ℕ) :=
  Fin n × {p : ↥s × ↥s // p.1 ≠ p.2}

theorem probe_wire_sum (s : Finset X) (n : ℕ) (d : X → X → ℝ)
    (hd : ∀ x ∈ s, d x x = 0) :
    (∑ w : ProbeWire s n, d w.2.val.1.val w.2.val.2.val) = probeWeight s n d := by
  have h : (∑ p : {p : ↥s × ↥s // p.1 ≠ p.2}, d p.val.1.val p.val.2.val) =
      ∑ p : ↥s × ↥s, d p.1.val p.2.val := by
    have hz : (∑ p : {p : ↥s × ↥s // ¬ p.1 ≠ p.2}, d p.val.1.val p.val.2.val) = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      rw [not_not.mp p.property]
      exact hd _ p.val.2.property
    have he := Fintype.sum_subtype_add_sum_subtype (fun p : ↥s × ↥s => p.1 ≠ p.2)
      (fun p => d p.1.val p.2.val)
    rw [hz, add_zero] at he
    exact he
  unfold ProbeWire probeWeight
  rw [Fintype.sum_prod_type]
  simp only [h, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  congr 1
  calc
    _ = ∑ x ∈ s.attach, ∑ y ∈ s, d x.val y := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact Finset.sum_attach s (d x.val)
    _ = _ := Finset.sum_attach s (fun x => ∑ y ∈ s, d x y)

end
end Q484.Tensor

