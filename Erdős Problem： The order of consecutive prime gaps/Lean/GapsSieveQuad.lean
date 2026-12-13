import GapsSieveQuadCore
import GapsSieveCRT
import GapsSieveCRTBox
open Finset Filter
namespace Gaps.Sieve
variable {K W N w : ℕ}
theorem active_bound {s t : ℝ} {f : (Fin K → ℕ) → ℝ}
    (hn : 1 ≤ N) (le : s+s ≤ t)
    (hf : ∀ d ∈ box K W N, f d ≠ 0 → (∏ i,(d i:ℝ)) ≤ (N:ℝ)^s)
    (z) (hz : z ∈ active W N f ×ˢ active W N f) :
    tupleFree z ∧ (∀ i, (z.1 i).Coprime W ∧ (z.2 i).Coprime W) ∧
      (modulus z:ℝ) ≤ (N:ℝ)^t := by
  obtain ⟨hd,he⟩ := mem_product.mp hz
  exact crt_box hn le (by simpa only [Nat.cast_prod] using hf)
    (mem_filter.mp hd).1 (mem_filter.mp he).1 (mem_filter.mp hd).2 (mem_filter.mp he).2

theorem quad_plain (K : ℕ) {ε : ℝ} (he : 0<ε) :
    ∃ w : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (W b : ℕ) (H : Fin K → ℕ), Good w W N H →
      ∀ (U : ℝ) (f : (Fin K → ℕ) → ℝ), 0 ≤ U → (∀ d ∈ box K W N, |f d| ≤ U) →
      (∀ d ∈ box K W N, f d ≠ 0 → (∏ i, (d i:ℝ)) ≤ (N:ℝ)^(9/20:ℝ)) →
      |(∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] then poly W N H f n ^ 2 else 0) -
        N/(W:ℝ) * diag W N f| ≤ U^2 * ((N:ℝ)^(0.96:ℝ) + N/(W:ℝ) * (ε * mass W N ^ K)) := by
  obtain ⟨w,ht⟩ := tensor_crt K he
  refine ⟨w,?_⟩
  filter_upwards [crt_plain_total K, eventually_ge_atTop 1] with N hc hn
  intro W b H hg U f hu hb hs
  have good := active_bound hn (show (9/20:ℝ)+9/20 ≤ 0.91 by norm_num) hs
  refine quadratic H f U _ _ _ (fun n => n ≡ b [MOD W]) none hu (by positivity) hb
    (hc W b H _ hg.pos (fun z hz => (good z hz).1) (fun z hz => (good z hz).2.1)
      (fun z hz => (good z hz).2.2)) (ht W N H none ?_ U f hb)
  intro p hp _ cp
  have h := hp.coprime_iff_not_dvd.mp cp
  exact ⟨lt_of_not_ge (fun h' => h (hg.small p hp h')),hg.inj p hp h,by simp⟩

theorem quad_prime (K : ℕ) (bv : ∀ B : ℕ, ∀ᶠ N : ℕ in atTop,
    ∑ q ∈ Icc 1 ⌊(N:ℝ) ^ (1 / 3 : ℝ)⌋₊, crtError N q ≤ (N:ℝ) / (Real.log N)^B)
    {ε : ℝ} (he : 0<ε) : ∃ w : ℕ, ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (W b h : ℕ) (H : Fin K → ℕ),
    Good w W N H → (W:ℝ) ≤ (N:ℝ)^(0.1:ℝ) → (h:ℝ) ≤ Real.log N → (b+h).Coprime W →
    (∀ p : ℕ, p.Prime → ¬p ∣ W → ∀ i, H i % p ≠ h % p) →
    ∀ (U : ℝ) (f : (Fin K → ℕ) → ℝ), 0 ≤ U → (∀ d ∈ box K W N, |f d| ≤ U) →
    (∀ d ∈ box K W N, f d ≠ 0 → (∏ i, (d i:ℝ)) ≤ (N:ℝ)^(1/20:ℝ)) →
    |(∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] ∧ (n+h).Prime then poly W N H f n ^ 2 else 0) -
      ((Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N)/W.totient * diag W N f| ≤
        U^2 * ((N:ℝ)/(Real.log N)^A + ((Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N)/W.totient * (ε * mass W N ^ K)) := by
  obtain ⟨w,ht⟩ := tensor_crt K he
  refine ⟨w,fun A => ?_⟩
  filter_upwards [crt_prime_total_of_bv K A bv, eventually_ge_atTop 1] with N hc hn
  intro W b h H hg hw hh cop inj U f hu hb hs
  have good := active_bound hn (show (1/20:ℝ)+1/20 ≤ 0.1 by norm_num) hs
  refine quadratic H f U _ _ _ (fun n => n ≡ b [MOD W] ∧ (n+h).Prime) (some h) hu ?_ hb
    (hc W b h H _ hg.pos hw hh cop (fun z hz => (good z hz).1) (fun z hz => (good z hz).2.1)
      (fun z hz => (good z hz).2.2)) (ht W N H (some h) ?_ U f hb)
  · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.monotone_primeCounting (show N ≤ 2*N by omega))) (by positivity)
  intro p hp _ cp
  have hd := hp.coprime_iff_not_dvd.mp cp
  exact ⟨lt_of_not_ge (fun h' => hd (hg.small p hp h')),hg.inj p hp hd,by simpa using inj p hp hd⟩
#print axioms quad_plain
#print axioms quad_prime
end Gaps.Sieve
