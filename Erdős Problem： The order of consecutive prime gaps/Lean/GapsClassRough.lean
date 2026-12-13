import GapsAverage
import GapsClassFixed
open Finset Filter
namespace Gaps.Sieve

theorem ClassEstimate.for_rough {m K w : ℕ} {c C : ℝ}
    (h : ClassEstimate m K w c C) (hc : 0 < C) : RoughMoments m K c := by
  classical
  obtain ⟨a,ha,counts⟩ := allowed_count K
  refine ⟨a/C,div_pos ha hc,?_⟩
  obtain ⟨D,bd⟩ := modulus_bound 1 w K
  filter_upwards [bd,h D,eventually_gt_atTop 1] with N bound hN hn
  intro H mono adm hh
  let W := shiftModulus 1 w H
  have hp : 0 < W := shiftModulus_pos one_pos w mono
  have good : Good w W N H :=
    ⟨hp,fun _ pp hw => small_dvd_modulus 1 H pp hw,fun _ pp notdiv => distinct_modulus pp notdiv,hh⟩
  let S := (range W).filter (fun b => ∀ i, Nat.Coprime (b+H i) W)
  have count : a * W * ((W.totient:ℝ)/W)^K ≤ (S.card:ℝ) := counts W hp H mono adm
  have htot := Nat.totient_pos.mpr hp
  have hs : (0:ℝ) < S.card := lt_of_lt_of_le (by positivity) count
  have cls := fun b (hb : b ∈ S) =>
    hN W b H good (bound H hh) (mem_filter.mp hb).2
  choose! f mom rest using cls
  have card : 0 < S.card := by exact_mod_cast hs
  have hnpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have logpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hn)
  have vb : 0 < varB W N := by unfold varB; positivity
  refine ⟨averageWeights S f,Moments.average card mom,?_⟩
  intro n sub
  have avg := average_support card (filter_subset _ _) mom
    (show 0 ≤ C * W * varB W N ^ K / N by positivity) (c := c)
    (fun b hb => rest b hb n sub)
  refine ⟨(mul_le_mul_of_nonneg_left avg.1 (by positivity : 0 ≤ a/C * N / Real.log N ^ K)).trans ?_,avg.2⟩
  calc
    _ = a * W * ((W.totient:ℝ)/W)^K / S.card := by
        unfold varB
        rw [mul_pow]
        field_simp
    _ ≤ 1 := (div_le_one hs).mpr count

theorem Estimates.rough (h : Estimates) :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℕ, 192*(m:ℝ) ≤ Real.log K →
       Real.log K ≤ 192*m+1 → ∃ c : ℝ, 0 < c ∧ RoughMoments m K c := by
  filter_upwards [h] with m hm
  intro K lo hi
  obtain ⟨_,c,_,hc,hC,est⟩ := hm K lo (by linarith)
  exact ⟨c,hc,est.for_rough hC⟩

#print axioms Estimates.rough
end Gaps.Sieve
