import Q484.Scales.LabelCost
import Q484.Scales.RadiusExp
import Q484.Scales.NodeBound
import Q484.Scales.NodeExp
import Q484.Scales.SpacingExp

namespace Q484.Quant
open Filter Q484.Main Q484.Stopping Q484.Scales

theorem real_sampling {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ) (h : κ → ℂ) (he : h e ≠ 0) (E : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) [NeZero N]
      (S : AddSubgroup (κ → ZMod N)) [Fintype S] (s : Finset ℤ)
      (C : ℤ → Submodule ℤ (κ → ℤ)),
      (∀ l ∈ s, ∀ v, l • v ∈ C l) → ∀ L q : ℕ,
      (L : ℤ) = (∏ l ∈ s, l) → 0 < (∏ l ∈ s, l) → 0 < q →
      (∀ v : κ → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) →
        (fun i => (v i : ZMod N)) ∈ S) →
      (∀ a : κ → ℤ, a ≠ 0 → (∀ i, |a i| < (N : ℤ)) →
        (∀ v : κ → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) → (N : ℤ) ∣ ∑ i, a i * v i) →
        ‖(N : ℂ) * h e / L‖ * radius 1 n 0 (h e) ≤ ‖integralForm ℂ a h‖) →
      ∀ m : ℕ, Fintype.card (Multiplicative (κ → ZMod N)) = m * Fintype.card (Multiplicative S) →
      n ^ 14 ≤ m → (2*L)^(Fintype.card κ) ≤ n → L ≤ n → q ≤ m → N ≤ m^E →
      ∃ T : Matrix (Multiplicative (κ → ZMod N)) (Multiplicative S × Fin m) ℂ,
        T * sampleJets (latticePair S) (latticeNode h) m = 1 ∧
        sampleJets (latticePair S) (latticeNode h) m * T = 1 ∧
        (∀ p f, ‖sampleJets (latticePair S) (latticeNode h) m p f‖ ≤
          Real.exp (((E:ℝ)+6)*m*Real.log m)) ∧
        ∀ f p, ‖T f p‖ ≤ Real.exp (((E:ℝ)+6)*m*Real.log m) := by
  let R := ∑ i, ‖h i‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 4,
    ht.eventually (eventually_ge_atTop (1 + R)), ht.eventually (eventually_ge_atTop (2 / ‖h e‖)),
    ht.eventually (eventually_ge_atTop ((1+‖h e‖) / ‖h e‖)),
    ht.eventually (eventually_ge_atTop (Real.exp 1))] with n h4 hR' hz hz' hexp
  intro N _ S _ s C hC L q hL hs hq hS ha m hm hsize hu hsmall hqm hN
  have hLp : 0 < L := by exact_mod_cast (show (0:ℤ) < L by omega)
  have hnm : n ≤ m := (Nat.le_self_pow (by decide : 14 ≠ 0) n).trans hsize
  have hcast : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0:ℝ) < m := by positivity
  have hlog : 1 ≤ Real.log m := (Real.le_log_iff_exp_le hm0).mpr (hexp.trans hcast)
  have hlog0 : 0 ≤ Real.log m := by linarith
  have hcost : (frequencyLabels κ L).card * n^12 ≤ m := by
    refine (Nat.mul_le_mul_right _ ((frequencyLabels_card κ L).trans hu)).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by omega) (show 13 ≤ 14 by decide)).trans hsize
  have hr : Real.exp (-((n:ℝ)^12)) ≤ ‖(N:ℂ)*h e/L‖ * radius 1 n 0 (h e) := by
    have hn : stageSize 1 n (0+1) = n := by simp [stageSize]
    apply le_trans _ (radius_exp (d:=1) (n:=n) (j:=0) he (NeZero.pos N) hLp
      (by rw [hn]; exact hsmall) (by rw [hn]; exact hz') (by rw [hn]; exact h4))
    rw [hn]
  have hcost' : ((frequencyLabels κ L).card:ℝ) * (n:ℝ)^12 ≤ (m:ℝ) * Real.log m := by
    refine le_trans ?_ (le_mul_of_one_le_right hm0.le hlog)
    exact_mod_cast hcost
  obtain ⟨T, hi, hi', hf, hg⟩ := lattice_sampling S e h he s C hC L q hL hs hq hS _ ha m hm
    (Real.log m) (3 * Real.log m) ((n:ℝ)^12) ((N:ℝ)*R) (((E:ℝ)+1)*Real.log m)
    (Real.exp_log hm0).ge hlog0 (by positivity) (by positivity) (by positivity) (by positivity)
    (node_exp hR hm1 (hR'.trans hcast) hN) hcost' (node_bound h)
    (spacing_exp he (NeZero.pos N) hLp hq (hsmall.trans hnm) hqm (hz.trans hcast))
    hr
  refine ⟨T, hi, hi', fun p f => (hf p f).trans (Real.exp_le_exp.mpr ?_),
    fun f p => (hg f p).trans (Real.exp_le_exp.mpr ?_)⟩
  · nlinarith [mul_nonneg hm0.le hlog0]
  · exact le_of_eq (by ring)

end Q484.Quant

