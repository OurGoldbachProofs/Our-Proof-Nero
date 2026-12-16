import Q484.Local.DiscJet
import Q484.Local.DiscWeightIntegral

namespace Q484.Local
open MvPolynomial
variable {n l : ℕ} {F : Type} [NormedField F]

private theorem discFiniteNorm {ι : Type} (s : Finset ι) (f : ι → F)
    (ultra : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {B : ℝ} (hb : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ultra _ _).trans (max_le (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem discCoefficient (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F)
    (P : (Fin l → ℕ) → F) (A J : ℕ)
    (ultra : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {M δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hx : ‖x‖ ≤ 1)
    (hP : ∀ k, ‖P k‖ * δ ^ (∑ i, k i) ≤ M)
    (j : Fin l → ℕ) (e : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ) :
    ‖(discJet h x A J P j).coeff e‖ ≤ M / δ ^ (A+J) := by
  have hm := (mul_nonneg (norm_nonneg _) (pow_nonneg hd.le _)).trans (hP 0)
  have hb : 0 ≤ M / δ ^ (A+J) := by positivity
  simp only [discJet, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  refine discFiniteNorm _ _ ultra hb fun k hk => discFiniteNorm _ _ ultra hb fun a _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (discWeightIntegral h x hx ultra k j a e)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hd.le hd1 ((mem_discIndices _ _ _).mp hk)) (norm_nonneg _)).trans (hP k)

end Q484.Local
