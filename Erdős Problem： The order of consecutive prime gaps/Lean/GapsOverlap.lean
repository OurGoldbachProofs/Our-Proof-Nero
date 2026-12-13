import GapsOverlapUniform
import GapsOverlapScale

open Finset Filter
namespace Gaps.Overlap

private theorem count_weight (A : Finset ℕ) (N z D K : ℕ) (b : ℝ) (hb : 0 < b)
    (hz : 2 ≤ z) (hd : 1 < D) (hN : 1 ≤ Real.log N)
    (mean : 2*(2*K:ℝ)*Real.log z ≤ Real.log D / 2)
    (hpow : (D:ℝ)^8 * Real.log N ^ (2*K) ≤ N)
    (hlog : b*Real.log N ≤ Real.log z)
    (hA : A.card ≤ 2*K) (B : ℝ) (hB : 0 < B) (f : ℕ → ℝ)
    (hf : ∀ n ∈ Ioc N (2*N), f n ≤ B ∧
      (0 < f n → ∀ p ∈ (z+1).primesBelow, ∀ a ∈ A, ¬ p ∣ n+a)) :
    ∑ n ∈ Ioc N (2*N), f n ≤
      (B*(2*(1+b⁻¹)^(2*K)+1)) * N * (singular (z+1).primesBelow A + 1) / Real.log N ^ A.card := by
  have ln : 0 < Real.log N := by linarith
  have lz : 0 < Real.log z := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have cnt := uniform A N z D hz hd (le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show (A.card:ℝ) ≤ 2*K by exact_mod_cast hA) (by norm_num)) lz.le) mean)
  have sn := singular_nonneg (z+1).primesBelow A (fun _ hp => (Nat.mem_primesBelow.mp hp).2)
  have sc : Real.log N ^ A.card ≤ (1+b⁻¹)^(2*K)*Real.log z ^ A.card := by
    have h : Real.log N ≤ (1+b⁻¹)*Real.log z := by
      rw [add_mul,one_mul]
      have : Real.log N ≤ b⁻¹ * Real.log z := (le_inv_mul_iff₀ hb).mpr hlog
      linarith
    refine (pow_le_pow_left₀ ln.le h A.card).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by have := inv_pos.mpr hb; linarith) hA) (by positivity)
  have bound := mul_le_mul_of_nonneg_left sc
    (show 0 ≤ 2*(N:ℝ)*singular (z+1).primesBelow A by positivity)
  have adj : (2*(N:ℝ)*singular (z+1).primesBelow A / Real.log z ^ A.card) * Real.log N ^ A.card ≤
      2*(N:ℝ)*singular (z+1).primesBelow A * (1+b⁻¹)^(2*K) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc (2*(N:ℝ)*_)]
    exact bound
  have err := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN hA) (show 0 ≤ (D:ℝ)^8 by positivity)).trans hpow
  let good := fun n : ℕ => ∀ p ∈ (z+1).primesBelow, ∀ a ∈ A, ¬ p ∣ n+a
  calc
    _ ≤ ∑ n ∈ Ioc N (2*N), if good n then B else 0 := by
      apply sum_le_sum
      intro n hn
      split
      · exact (hf n hn).1
      · next h => exact le_of_not_gt (fun pos => h ((hf n hn).2 pos))
    _ = (((Ioc N (2*N)).filter good).card : ℝ) * B := by rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right cnt hB.le).trans
      rw [le_div_iff₀ (by positivity),mul_right_comm _ B,add_mul]
      refine (mul_le_mul_of_nonneg_right (add_le_add adj err) hB.le).trans ?_
      have h1 : 0 ≤ B * N * singular (z+1).primesBelow A := by positivity
      have h2 : 0 ≤ B * N * (1+b⁻¹)^(2*K) := by positivity
      linarith

theorem estimates (K : ℕ) (hK : 1 ≤ K) (B c : ℝ) (hB : 0 < B) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ z : ℕ, 2 ≤ z ∧ z ≤ N ∧
    Real.log z ≤ c*Real.log N ∧
    ∀ w : Finset ℕ → ℕ → ℝ, ∀ H H' : Finset ℕ, H.card = K → H'.card = K →
    (∀ n ∈ Ioc N (2*N), 0 ≤ w H n ∧ w H n ≤ B ∧
      (0 < w H n → ∀ p ∈ (z+1).primesBelow, ∀ a ∈ H, ¬ p ∣ n+a)) →
    (∀ n ∈ Ioc N (2*N), 0 ≤ w H' n ∧ w H' n ≤ B ∧
      (0 < w H' n → ∀ p ∈ (z+1).primesBelow, ∀ a ∈ H', ¬ p ∣ n+a)) →
    (∑ n ∈ Ioc N (2*N), w H n * w H' n ≤
      C * N * (singular (z+1).primesBelow (H ∪ H') + 1) / Real.log N ^ (H ∪ H').card) ∧
    ∀ t : ℕ, t ∉ H → ∑ n ∈ Ioc N (2*N), (if Nat.Prime (n+t) then w H n else 0) ≤
      C * N * (singular (z+1).primesBelow (insert t H) + 1) / Real.log N ^ (K+1) := by
  obtain ⟨b,hb,ev⟩ := scales K c hc
  let L := B*B+B
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L*(2*(1+b⁻¹)^(2*K)+1),by positivity,?_⟩
  filter_upwards [ev, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with N e hl
  obtain ⟨z,D,hz,hzn,hb',hc',hd,mean,hpow⟩ := e
  refine ⟨z,hz,hzn,hc',?_⟩
  intro w H H' h h' r s
  constructor
  · refine count_weight (H ∪ H') N z D K b hb hz hd hl mean hpow hb'
      ((card_union_le H H').trans (by omega)) L hL (fun n => w H n * w H' n) ?_
    intro n hn
    obtain ⟨a,b',d⟩ := r n hn
    obtain ⟨e',f,g⟩ := s n hn
    refine ⟨(mul_le_mul b' f e' hB.le).trans (by unfold L; linarith),?_⟩
    intro pos p hp i hi
    obtain ⟨u,v⟩ := (mul_pos_iff.mp pos).resolve_right (fun hneg => (not_lt.mpr a) hneg.1)
    exact (mem_union.mp hi).elim (d u p hp i) (g v p hp i)
  · intro t ht
    have card : (insert t H).card = K+1 := by rw [card_insert_of_notMem ht,h]
    rw [← card]
    refine count_weight (insert t H) N z D K b hb hz hd hl mean hpow hb' (by omega) L hL (fun n => if Nat.Prime (n+t) then w H n else 0) ?_
    intro n hn
    split
    · next pp =>
      refine ⟨(r n hn).2.1.trans (by unfold L; nlinarith),?_⟩
      intro pos p hp i hi
      rcases mem_insert.mp hi with rfl|hi
      · intro div
        have eq := (Nat.prime_dvd_prime_iff_eq (Nat.mem_primesBelow.mp hp).2 pp).mp div
        have := (Nat.mem_primesBelow.mp hp).1
        have := (mem_Ioc.mp hn).1
        omega
      · exact (r n hn).2.2 pos p hp i hi
    · exact ⟨hL.le,fun pos => False.elim (lt_irrefl _ pos)⟩
#print axioms estimates
end Gaps.Overlap
