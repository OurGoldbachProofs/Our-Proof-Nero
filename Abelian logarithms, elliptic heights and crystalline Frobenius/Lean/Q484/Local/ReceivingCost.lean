import Q484.Local.ReceiveScale
import Q484.Local.CoefficientHeight
import Q484.AddChange.IntegerCost

namespace Q484.Local
open NumberField Module Q484.Division IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

noncomputable def receivingCost (p : ℕ) (B : ℝ) (w : FinitePlace F) : ℝ :=
  (-Real.log (w (p : F)) / Real.log p) * B

theorem receivingCost_nonneg (p : ℕ) [hp : Fact p.Prime] {B : ℝ} (hb : 0 ≤ B)
    (w : FinitePlace F) : 0 ≤ receivingCost p B w := by
  refine mul_nonneg (div_nonneg (neg_nonneg.mpr (Real.log_nonpos
    (NonnegHomClass.apply_nonneg w _) ?_)) (Real.log_pos (by exact_mod_cast hp.out.one_lt)).le) hb
  exact (show IsNonarchimedean w from fun x y => map_add_le_max w x y).apply_natCast_le_one
    (by simp) (map_one w)

/-- Charging the same binary local bound at every prime over p costs that
bound once after normalization by the global degree. -/
theorem receivingCost_sum (p : ℕ) [hp : Fact p.Prime] {B : ℝ} (hb : 0 ≤ B)
    (s : Finset (FinitePlace F)) :
    (∑ w ∈ s, receivingCost p B w / finrank ℚ F) ≤ B := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.out.one_lt)
  have he := Q484.AddChange.integerCost_le p hp.out.pos s
  calc
    _ = (∑ w ∈ s, Real.log ((w (p : F))⁻¹) / finrank ℚ F) / Real.log p * B := by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro w _
      rw [Real.log_inv]
      unfold receivingCost
      ring
    _ ≤ B := mul_le_of_le_one_left hb ((div_le_one hl).mpr he)

theorem receivingCost_add (p : ℕ) [Fact p.Prime] {B : ℝ} (hb : 0 ≤ B)
    (s : Finset (FinitePlace F)) (f : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ) :
    coefficientCost s (fun w => f w + receivingCost p B w) a ≤ coefficientCost s f a + B := by
  simp only [coefficientCost, add_div, Finset.sum_add_distrib]
  linarith [receivingCost_sum p hb s]

theorem receivingCost_bound {K : Type} [Field K] [NumberField K] [Algebra K F]
    (p : ℕ) [hp : Fact p.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F))) (x : F) (B : ℝ)
    (h : ‖algebraMap F (receiveField F p place v) x‖ ≤ (2 : ℝ)^B) :
    FinitePlace.mk (vPrime (NeZero.ne place) v) x ≤
      (2 : ℝ)^receivingCost p B (FinitePlace.mk (vPrime (NeZero.ne place) v)) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < finrank ℚ F from Module.finrank_pos).ne'
  have hc := (receive_scale_le F p place v x ((2 : ℝ)^B) (by positivity)).mpr h
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hc
  refine hc.trans_eq (congrArg (fun t : ℝ => (2 : ℝ)^t) ?_)
  unfold ballWeight receivingCost
  rw [div_right_comm, div_mul_cancel₀ _ hd, mul_comm]

end Q484.Local
