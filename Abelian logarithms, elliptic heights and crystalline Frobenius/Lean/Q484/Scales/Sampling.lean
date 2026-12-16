import Q484.Scales.LabelCost
import Q484.Scales.RadiusExp
import Q484.Scales.NodeBound
import Q484.Scales.NodeExp
import Q484.Scales.SpacingExp

namespace Q484.Scales
open Filter Q484.Main Q484.Stopping

theorem scaled_sampling {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ) (h : κ → ℂ) (he : h e ≠ 0) {b d : ℕ} (hb : 0 < b) (E : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ j < d, ∀ (N : ℕ) [NeZero N]
      (S : AddSubgroup (κ → ZMod N)) [Fintype S] (s : Finset ℤ)
      (C : ℤ → Submodule ℤ (κ → ℤ)),
      (∀ l ∈ s, ∀ v, l • v ∈ C l) → ∀ L q : ℕ,
      (L : ℤ) = (∏ l ∈ s, l) → 0 < (∏ l ∈ s, l) → 0 < q →
      (∀ v : κ → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) →
        (fun i => (v i : ZMod N)) ∈ S) →
      (∀ a : κ → ℤ, a ≠ 0 → (∀ i, |a i| < (N : ℤ)) →
        (∀ v : κ → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) → (N : ℤ) ∣ ∑ i, a i * v i) →
        ‖(N : ℂ) * h e / L‖ * radius d (level b d r) j (h e) ≤ ‖integralForm ℂ a h‖) →
      ∀ m : ℕ, Fintype.card (Multiplicative (κ → ZMod N)) = m * Fintype.card (Multiplicative S) →
      stageSize d (level b d r) j ≤ m → L ≤ 2^(window b r j ^ 2) → q ≤ m → N ≤ m^E →
      ∃ T : Matrix (Multiplicative (κ → ZMod N)) (Multiplicative S × Fin m) ℂ,
        T * sampleJets (latticePair S) (latticeNode h) m = 1 ∧
        sampleJets (latticePair S) (latticeNode h) m * T = 1 ∧
        (∀ p f, ‖sampleJets (latticePair S) (latticeNode h) m p f‖ ≤
          Real.exp (((E:ℝ)+6)*m*Real.log m)) ∧
        ∀ f p, ‖T f p‖ ≤ Real.exp (((E:ℝ)+6)*m*Real.log m) := by
  let R := ∑ i, ‖h i‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (level_top b d)
  filter_upwards [eventually_ge_atTop (6 * Fintype.card κ + 4),
    (level_top b d).eventually (eventually_ge_atTop 4),
    ht.eventually (eventually_ge_atTop (1 + R)), ht.eventually (eventually_ge_atTop (2 / ‖h e‖)),
    ht.eventually (eventually_ge_atTop ((1+‖h e‖) / ‖h e‖)),
    ht.eventually (eventually_ge_atTop (Real.exp 1))] with r hr h4 hR' hz hz' hexp
  intro j hj N _ S _ s C hC L q hL hs hq hS ha m hm hsize hu hqm hN
  have hLp : 0 < L := by exact_mod_cast (show (0:ℤ) < L by omega)
  let n := stageSize d (level b d r) (j+1)
  have hn : level b d r ≤ n := stageSize_ge _ _ _ (by omega)
  have hnm : n ≤ m := (stageSize_anti d (level b d r) (by omega)
    (show j ≤ j+1 by omega)).trans hsize
  have hcast : (level b d r : ℝ) ≤ m := Nat.cast_le.mpr (hn.trans hnm)
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0:ℝ) < m := by positivity
  have hlog : 1 ≤ Real.log m := (Real.le_log_iff_exp_le hm0).mpr (hexp.trans hcast)
  have hlog0 : 0 ≤ Real.log m := by linarith
  obtain ⟨hsmall, hcost⟩ := label_cost (κ := κ) hb hj hr hLp hu hsize
  have hcost' : ((frequencyLabels κ L).card:ℝ) * (n:ℝ)^12 ≤ (m:ℝ) * Real.log m := by
    refine le_trans ?_ (le_mul_of_one_le_right hm0.le hlog)
    exact_mod_cast hcost
  obtain ⟨T, hi, hi', hf, hg⟩ := lattice_sampling S e h he s C hC L q hL hs hq hS _ ha m hm
    (Real.log m) (3 * Real.log m) ((n:ℝ)^12) ((N:ℝ)*R) (((E:ℝ)+1)*Real.log m)
    (Real.exp_log hm0).ge hlog0 (by positivity) (by positivity) (by positivity) (by positivity)
    (node_exp hR hm1 (hR'.trans hcast) hN) hcost' (node_bound h)
    (spacing_exp he (NeZero.pos N) hLp hq (hsmall.trans hnm) hqm (hz.trans hcast))
    (radius_exp he (NeZero.pos N) hLp hsmall (hz'.trans (Nat.cast_le.mpr hn)) (h4.trans hn))
  refine ⟨T, hi, hi', fun p f => (hf p f).trans (Real.exp_le_exp.mpr ?_),
    fun f p => (hg f p).trans (Real.exp_le_exp.mpr ?_)⟩
  · nlinarith [mul_nonneg hm0.le hlog0]
  · exact le_of_eq (by ring)

end Q484.Scales
