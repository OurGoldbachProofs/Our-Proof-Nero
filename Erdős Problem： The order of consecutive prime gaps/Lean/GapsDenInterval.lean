import Mathlib
namespace Gaps.Density
variable {K : ℕ}

theorem perturb {R : ℝ} (hR : 1 < R) {h : Fin K → ℕ} (mono : StrictMono h) :
    ∃ (a b : Fin K → ℝ) (δ : ℝ), (∀ i, 0 < a i) ∧ (∀ i, b i < 1) ∧
    (∀ i, a i < b i) ∧ (∀ i j, i < j → b i < a j) ∧ 0 < δ ∧
    ∀ y : ℕ, 0 < y → ∀ H : Fin K → ℕ,
    (∀ i, a i * y ≤ (H i : ℝ) ∧ (H i : ℝ) ≤ b i * y) →
    StrictMono H ∧ (∀ i j, i < j → δ*y < ((H j - H i : ℕ) : ℝ)) ∧
    (∀ i, (H i : ℝ) < y) ∧
    ∀ i j k l, i < j → k < l →
      (R+1) * ((h j - h i : ℕ) : ℝ) < ((h l - h k : ℕ) : ℝ) →
      R * ((H j - H i : ℕ) : ℝ) < ((H l - H k : ℕ) : ℝ) := by
  let t := R + 2
  have ht : 3 < t := by unfold t; linarith
  have pt : 0 < t := by linarith
  let D := t * ((Finset.univ.sup h : ℕ) : ℝ) + 3
  have pD : 0 < D := by unfold D; positivity
  let a (i : Fin K) := (t * h i + 1) / D
  let b (i : Fin K) := (t * h i + 2) / D
  have hb : ∀ i, b i < 1 := by
    intro i
    apply (div_lt_one pD).2
    have m : (h i : ℝ) ≤ ((Finset.univ.sup h : ℕ) : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := h) (Finset.mem_univ i))
    unfold D
    linarith [mul_le_mul_of_nonneg_left m pt.le]
  have step : ∀ i j, i < j → t * h i + 3 < t * h j := by
    intro i j ij
    have z : (h i : ℝ) + 1 ≤ h j := by exact_mod_cast mono ij
    linarith [mul_le_mul_of_nonneg_left z pt.le]
  have sep : ∀ i j, i < j → b i < a j := by
    intro i j ij
    exact (div_lt_div_iff_of_pos_right pD).mpr (by linarith [step i j ij])
  refine ⟨a,b,1/D,fun i => by unfold a; positivity,hb,
    fun i => (div_lt_div_iff_of_pos_right pD).mpr (by linarith),sep,by positivity,?_⟩
  intro y hy H box
  have yp : 0 < (y : ℝ) := by positivity
  have hm : StrictMono H := by
    intro i j ij
    exact_mod_cast ((box i).2.trans_lt ((mul_lt_mul_of_pos_right (sep i j ij) yp).trans_le
      (box j).1))
  have py : 0 < (y:ℝ) / D := by positivity
  have bounds : ∀ i j, i < j →
      (t * ((h j - h i : ℕ) : ℝ) - 1) * (y / D) ≤ ((H j - H i : ℕ) : ℝ) ∧
      ((H j - H i : ℕ) : ℝ) ≤ (t * ((h j - h i : ℕ) : ℝ) + 1) * (y / D) := by
    intro i j ij
    rw [Nat.cast_sub (hm ij).le,Nat.cast_sub (mono ij).le]
    have hlo := sub_le_sub (box j).1 (box i).2
    have hhi := sub_le_sub (box j).2 (box i).1
    unfold a b at hlo hhi
    constructor
    · convert hlo using 1; ring
    · convert hhi using 1; ring
  refine ⟨hm,?_,fun i => (box i).2.trans_lt (by simpa using mul_lt_mul_of_pos_right (hb i) yp),?_⟩
  · intro i j ij
    apply lt_of_lt_of_le _ (bounds i j ij).1
    rw [Nat.cast_sub (mono ij).le,one_div,inv_mul_eq_div]
    exact lt_mul_of_one_lt_left py (by linarith [step i j ij])
  intro i j k l ij kl better
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (bounds i j ij).2 (by linarith : 0 ≤ R))
  apply lt_of_lt_of_le _ (bounds k l kl).1
  rw [← mul_assoc]
  apply mul_lt_mul_of_pos_right _ py
  have pos : (1:ℝ) ≤ ((h j - h i : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (mono ij)
  have tt : t = R+2 := rfl
  linarith only [tt,mul_lt_mul_of_pos_left better pt,mul_le_mul_of_nonneg_left pos pt.le]
#print axioms perturb
end Gaps.Density
