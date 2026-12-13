import GapsFacKey
import GapsFacWitness
open Finset Filter
open scoped Classical
namespace Gaps.Fac
variable {K k M L : ℕ}

theorem explicit_bound (hk : 0 < k) (hm : k ≤ M) (hK : K = M*2^L)
    (mom : FixedMoments k K) :
    (k.factorial : ℝ) ≤ Real.exp (2*(M:ℝ)) * (2:ℝ)^(1537*k) * Ffix k := by
  choose r π hr using witness hk hm hK mom
  let s := fun σ => univ.image (r σ)
  have hs (σ) : (s σ).card = k := by simp [s,card_image_of_injective _ (hr σ).1.injective]
  refine union_bound (level L) s hs ?_ π (fun σ => (hr σ).2.2.1) ?_ (level_count hK)
  · intro σ
    dsimp only [s]
    rw [Finset.sum_image (hr σ).1.injective.injOn]
    exact (hr σ).2.1
  · intro σ
    exact sorted_by_rank _ _ _ _ (hr σ).1 (fun i => mem_image_of_mem _ (mem_univ i))
      _ _ (hr σ).2.2.2

theorem factorial (sieve : ∀ᶠ k : ℕ in atTop, ∀ K : ℕ, 216 ∣ K →
      192*(k:ℝ) ≤ Real.log K → Real.log K ≤ 192*k+1 → FixedMoments k K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, k.factorial * Real.exp (-C*k) ≤ (Ffix k : ℝ) := by
  refine ⟨4+1537*Real.log 2,by positivity,?_⟩
  filter_upwards [sieve,eventually_ge_atTop 216] with k hs hk
  obtain ⟨M,L,hm,hM,d,lo,hi⟩ := parameters k hk
  have main := explicit_bound (L := L) (by omega : 0 < k) hm rfl (hs (M*2^L) (dvd_mul_of_dvd_left d _) lo hi)
  have hM' : (M : ℝ) ≤ 2*k := by exact_mod_cast hM
  have coeff : Real.exp (2*(M:ℝ)) * (2:ℝ)^(1537*k) ≤
      Real.exp ((4+1537*Real.log 2)*k) := by
    have hlog := Real.exp_nat_mul (Real.log 2) (1537*k)
    rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at hlog
    rw [← hlog,← Real.exp_add, Real.exp_le_exp]
    push_cast
    nlinarith
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact main.trans (mul_le_mul_of_nonneg_right coeff (by positivity))

theorem dyadic (r : ℕ) (hr : 1534 ≤ r) (hk : k = 216*2^r)
    (mom : FixedMoments k (k*2^L)) : (2:ℝ)^((r-1534)*k) < Ffix k := by
  apply dyadic_example hr hk
  exact explicit_bound (L := L) (by rw [hk]; positivity) le_rfl rfl mom

theorem log_bound (sieve : ∀ᶠ k : ℕ in atTop, ∀ K : ℕ, 216 ∣ K →
      192*(k:ℝ) ≤ Real.log K → Real.log K ≤ 192*k+1 → FixedMoments k K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, |Real.log (F k) - k*Real.log k| ≤ C*k :=
  log_F (factorial sieve)

#print axioms dyadic
#print axioms log_bound
#print axioms explicit_bound
#print axioms factorial
end Gaps.Fac
