import GapsSieveW
import GapsClassAPI
import GapsFixedMain
import GapsFac
open Finset Filter
namespace Gaps.Sieve

theorem ClassEstimate.for_fixed {m K w : ℕ} {c C : ℝ}
    (h : ClassEstimate m K w c C) : ClassMoments m K := by
  intro H mono adm A b hA cop
  let W := shiftModulus A w H
  have pos : 0 < W := shiftModulus_pos hA w mono
  have divides : A ∣ W := dvd_modulus A w H
  obtain ⟨r,_,rclass,rperm⟩ := extend_class hA pos divides adm cop
  obtain ⟨D,bound⟩ := modulus_bound A w K
  have growth := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have shifts : ∀ᶠ N : ℕ in atTop, ∀ i, (H i : ℝ) ≤ Real.log N :=
    eventually_all.mpr fun i => growth.eventually (eventually_ge_atTop _)
  filter_upwards [bound,h D,shifts] with N hW hN hH
  have good : Good w W N H :=
    ⟨pos,fun _ hp hw => small_dvd_modulus A H hp hw,fun _ hp hn => distinct_modulus hp hn,hH⟩
  obtain ⟨μ,mom,rest⟩ := hN W r H good (hW H hH) rperm
  exact ⟨μ,mom,fun n hn hp => (Nat.ModEq.of_dvd divides ((rest n hn).2 hp).1).trans rclass⟩

theorem Estimates.fixed (h : Estimates) :
     ∀ᶠ k : ℕ in atTop, ∀ K : ℕ, 216 ∣ K → 192*(k:ℝ) ≤ Real.log K →
       Real.log K ≤ 192*k+1 → FixedMoments k K := by
  filter_upwards [h] with m hm
  intro K _ lo hi
  obtain ⟨_,_,_,_,_,est⟩ := hm K lo (by linarith)
  exact est.for_fixed.fixed

#print axioms Estimates.fixed
end Gaps.Sieve
