import GapsBase
open Finset Filter
namespace Gaps.Sieve
variable {K A w p : ℕ} {H : Fin K → ℕ}

def shiftModulus (A w : ℕ) (H : Fin K → ℕ) : ℕ :=
  A * w.factorial * ∏ i, ∏ j, if i < j then H j - H i else 1

theorem shiftModulus_pos (hA : 0 < A) (w : ℕ) (mono : StrictMono H) :
    0 < shiftModulus A w H := by
  apply Nat.mul_pos (Nat.mul_pos hA (Nat.factorial_pos _))
  refine prod_pos fun i _ => prod_pos fun j _ => ?_
  split
  · next h => exact Nat.sub_pos_of_lt (mono h)
  · exact one_pos

theorem dvd_modulus (A w : ℕ) (H : Fin K → ℕ) : A ∣ shiftModulus A w H :=
  dvd_mul_of_dvd_left (dvd_mul_right A _) _

theorem small_dvd_modulus (A : ℕ) (H : Fin K → ℕ) (hp : p.Prime) (hw : p ≤ w) :
    p ∣ shiftModulus A w H :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hw) A) _

theorem distinct_modulus (_hp : p.Prime) (hn : ¬ p ∣ shiftModulus A w H) :
    Function.Injective (fun i => H i % p) := by
  have aux : ∀ i j, i < j → H i % p ≠ H j % p := by
    intro i j hij eq
    have hd : p ∣ H j - H i := by
      rcases le_total (H i) (H j) with le | le
      · exact (Nat.modEq_iff_dvd' le).mp eq
      · simp [Nat.sub_eq_zero_of_le le]
    apply hn
    unfold shiftModulus
    apply dvd_mul_of_dvd_right
    apply dvd_trans _ (dvd_prod_of_mem _ (mem_univ i))
    apply dvd_trans _ (dvd_prod_of_mem _ (mem_univ j))
    simpa [hij] using hd
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => aux _ _ h he.symm) (le_of_not_gt fun h => aux _ _ h he)

theorem modulus_bound (A w K : ℕ) :
    ∃ C : ℕ, ∀ᶠ N : ℕ in Filter.atTop, ∀ H : Fin K → ℕ,
      (∀ i, (H i : ℝ) ≤ Real.log N) → (shiftModulus A w H : ℝ) ≤ Real.log N ^ C := by
  refine ⟨1 + K*K, ?_⟩
  have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop ((A : ℝ)*w.factorial)),h.eventually
    (eventually_ge_atTop 1)] with N a b
  intro H bd
  change (A:ℝ)*w.factorial ≤ Real.log N at a
  change 1 ≤ Real.log N at b
  rw [shiftModulus,Nat.cast_mul,Nat.cast_mul,pow_add,pow_one,pow_mul]
  apply mul_le_mul a _ (by positivity) (by linarith)
  simp only [Nat.cast_prod]
  have card : (univ : Finset (Fin K)).card = K := by simp
  conv_rhs => rw [← card]
  simp only [← prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
    Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => ?_))
  split
  · exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (bd j)
  · simpa using b
#print axioms modulus_bound
end Gaps.Sieve
