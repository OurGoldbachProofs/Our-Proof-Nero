import Q484.Readout.WordUnique
import Q484.Local.DiscIndices
import Q484.Local.CoefficientHeight
import Q484.AddChange.IntegerCost

namespace Q484.PositiveSection
open Q484.Local Q484.Readout Q484.AddChange MvPolynomial NumberField
open scoped Classical
variable {I F U : Type} [Field F] {l : ℕ}
    (P : ∀ n : ℕ, (Fin n → Fin l) → U → MvPolynomial I F)

noncomputable def zeroWordSum (u : U) (k : Fin l → ℕ) :=
  wordCoefficient (fun a : Fin (∑ i, k i) → Fin l =>
    C (((∑ i, k i).factorial : F)⁻¹) * P _ a u) k

theorem zeroWordSum_eval (u : U) (k : Fin l → ℕ) (x : I → F) :
    eval x (zeroWordSum P u k) =
      wordCoefficient (fun a : Fin (∑ i, k i) → Fin l =>
        eval x (P _ a u) / ((∑ i,k i).factorial : F)) k := by
  unfold zeroWordSum wordCoefficient
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · simp only [map_mul, eval_C, div_eq_mul_inv, mul_comm]
  · exact map_zero _

theorem zeroWordSum_degree (K d : ℕ)
    (hd : ∀ n ≤ K, ∀ a u, (P n a u).totalDegree ≤ d)
    (u : U) (k : ↥(discIndices l K)) :
    (zeroWordSum P u k.val).totalDegree ≤ d := by
  unfold zeroWordSum wordCoefficient
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro a _
  split
  · exact (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      exact hd _ ((mem_discIndices _ _ _).mp k.property) a u)
  · simp

theorem zeroWordSum_coeff (u : U) (k : Fin l → ℕ) (j : I →₀ ℕ) :
    (zeroWordSum P u k).coeff j =
      wordCoefficient (fun a : Fin (∑ i, k i) → Fin l =>
        ((∑ i,k i).factorial : F)⁻¹ * (P _ a u).coeff j) k := by
  unfold zeroWordSum wordCoefficient
  rw [coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · rw [coeff_C_mul]
  · simp

variable [NumberField F]

private theorem zeroWordFinite {T : Type} [Fintype T] (v : FinitePlace F)
    (f : T → F) (B : ℝ) (h : ∀ i, v (f i) ≤ Real.exp B) :
    v (∑ i, f i) ≤ Real.exp B := by
  suffices ∀ s : Finset T, v (∑ i ∈ s, f i) ≤ Real.exp B from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Real.exp_pos B).le
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (map_add_le_max v _ _).trans (max_le (h i) ih)

set_option maxHeartbeats 1600000 in
theorem zeroWordSum_envelope (K : ℕ) (H : ℝ)
    (hP : jointEnvelope (K := F) (fun z => ∃ n ≤ K, ∃ a u j, (P n a u).coeff j = z) H) :
    jointEnvelope (K := F) (fun z => ∃ u, ∃ k : ↥(discIndices l K), ∃ j,
      (zeroWordSum P u k.val).coeff j = z)
      (H + Real.log (K.factorial : ℝ) + Real.log (((l:ℝ)+1)^K)) := by
  obtain ⟨f,a,hf,ha,hfin,harch,hcost⟩ := hP
  have h1 : 1 ≤ ((l:ℝ)+1)^K := one_le_pow₀ (by simp)
  refine ⟨fun v => f v + Real.log ((v (K.factorial : F))⁻¹),
    fun v => a v + Real.log (((l:ℝ)+1)^K),
    fun v => add_nonneg (hf v) (integerLog_nonneg _ v),
    fun v => add_nonneg (ha v) (Real.log_nonneg h1), ?_, ?_, ?_⟩
  · rintro v _ ⟨u,k,j,rfl⟩
    have hk := (mem_discIndices _ _ _).mp k.property
    rw [zeroWordSum_coeff, wordCoefficient]
    apply zeroWordFinite
    intro b
    split
    · have hv : 0 < v (K.factorial : F) :=
        v.val.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      rw [map_mul, map_inv₀, Real.exp_add, Real.exp_log (inv_pos.mpr hv), mul_comm]
      refine mul_le_mul (hfin v _ ⟨_,hk,b,u,j,rfl⟩) ?_ (by positivity) (Real.exp_pos _).le
      rw [← one_div, ← one_div]
      apply one_div_le_one_div_of_le hv
      obtain ⟨b',hb⟩ := Nat.factorial_dvd_factorial hk
      rw [hb, Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_right (NonnegHomClass.apply_nonneg v _)
        ((show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
          (by simp) (map_one v))
    · rw [map_zero]; positivity
  · rintro v _ ⟨u,k,j,rfl⟩
    have hk := (mem_discIndices _ _ _).mp k.property
    rw [zeroWordSum_coeff, wordCoefficient, map_sum, Real.exp_add,
      Real.exp_log (zero_lt_one.trans_le h1), mul_comm (Real.exp _)]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _b : Fin (∑ i, k.val i) → Fin l, Real.exp (a v)) ?_ ?_
    · apply Finset.sum_le_sum
      intro b _
      split
      · rw [map_mul, norm_mul, map_inv₀, norm_inv, map_natCast, Complex.norm_natCast]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
          (harch v _ ⟨_,hk,b,u,j,rfl⟩)
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
      · rw [map_zero,norm_zero]; positivity
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (Nat.cast_nonneg l) (le_add_of_nonneg_right zero_le_one) _).trans
          (pow_le_pow_right₀ (by simp) hk)) (Real.exp_pos _).le
  · intro s
    rw [coefficientCost_add]
    have hh := integerCost_le (F := F) K.factorial (Nat.factorial_pos _) s
    rw [add_assoc]
    apply add_le_add (hcost s)
    rw [coefficientCost, ← Finset.sum_mul, infinite_weight_normalized, one_mul]
    exact add_le_add hh le_rfl

end Q484.PositiveSection



