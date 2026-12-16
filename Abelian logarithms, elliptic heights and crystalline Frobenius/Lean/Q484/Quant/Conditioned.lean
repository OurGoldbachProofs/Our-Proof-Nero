import Q484.Quant.RealSampling
import Q484.Quant.SuppliedAvoidance
import Q484.Main.SelectedSequence

namespace Q484.Quant
open Filter Q484.Main Q484.Stopping Q484.Scales
open scoped Classical

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem conditioned {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ) (h : κ → ℂ) (he : h e ≠ 0)
    (p b k : ℕ) (hp : p.Prime) (hb : 1 ≤ b) (hk : 0 < k) (hf : Fintype.card κ ≤ b) :
    ∃ n₀ : ℕ, ∀ᶠ y : ℝ in atTop, ∀ n : ℕ, n₀ ≤ n → ∀ (F : Set (κ → ℤ)) (t : ℝ),
    0 < Module.finrank ℤ (integralSolutions F) →
    Module.finrank ℤ (integralSolutions F) ≤ b →
    (n:ℝ)^14 ≤ t → t ≤ (n:ℝ)^100 →
    (∀ f : κ → ℤ, (∀ i, |f i| ≤ (⌊(2:ℝ)^(4*y)⌋₊ : ℤ)) →
      ‖integralForm ℂ f h‖ < stageError 1 n 0 → ∀ z ∈ equationSpace ℂ F, integralForm ℂ f z = 0) →
    let P := primeWindowSet ⌊y⌋₊
    let L := ∏ l ∈ P, l
    (L:ℝ)^(2*b) ≤ t^((1:ℝ)/20) → (2*L)^Fintype.card κ ≤ n → L ≤ n →
    ∃ q : ℕ, ConditionedAt e h F P p k ⌈t⌉₊ q ∧
      t ≤ (sampledIndex F P q : ℝ) ∧ (sampledIndex F P q : ℝ) ≤ 2*t := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (real_sampling e h he k)
  refine ⟨max n₀ 204,?_⟩
  filter_upwards [supplied_avoidance e h he p b hb hf,eventually_ge_atTop (p:ℝ)] with y ha hy
  intro n hn₀
  obtain ⟨hn₀,hn⟩ := max_le_iff.mp hn₀
  have hsample := h₀ n hn₀
  intro F t hw hw' hmin hmax hs P L hpower hcost hL
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hmin
  obtain ⟨hpos,hδ,hδ'⟩ := radius_spec 1 n 0 (h e)
  have hsep : 2 * radius 1 n 0 (h e) * (2*t) * (2*t) ≤ 1 := by
    have h := stage_separation (d:=1) (j:=0) (by decide) hn
    simp only [stageSize,Nat.sub_zero,pow_one,Nat.cast_pow] at h
    refine le_trans ?_ h
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hδ (by norm_num))
      (mul_le_mul_of_nonneg_left hmax (by norm_num)) (by positivity)
      (by have := hpos.trans_le hδ; positivity))
      (mul_le_mul_of_nonneg_left hmax (by norm_num)) (by positivity)
      (by have := hpos.trans_le hδ; positivity)
  obtain ⟨q,hprime,hpq,hlt,hm,hm',hl,hu,havoid⟩ :=
    ha F _ hw' t _ _ ht hδ' hpos.le hsep hs hpower
  have hpool : ∀ l ∈ P, Nat.Prime l := fun _ hv => (primeWindow_mem hv).2.2
  obtain ⟨hN,hqN,hd,hqm⟩ := sampling_modulus P q _ k hpool hprime hw hk
  refine ⟨q,⟨hprime,hpq,hlt,hm,hm',hN,hqN,hd,?_⟩,hl,hu⟩
  intro C hC S
  let : ∀ l : ↥P, Fact l.val.Prime := fun l => ⟨hpool _ l.property⟩
  obtain ⟨hi,hcop⟩ := actual_index e P hqN hd F C hC p hp hprime hpq.ne
    (fun hmem => (Nat.le_floor hy).not_gt (primeWindow_mem hmem).1)
    (fun hmem => (hlt q hmem).false)
  refine ⟨hi,hcop,?_⟩
  intro _ _
  obtain ⟨hprod,hlpos,_,_⟩ := primeInts_spec hpool
  have hmult := poolPullback_multiple P C
  have hsum := poolPullback_sup P C F (integralSolutions F) (fun _ hv => hv) hC
  have hsp := havoid _ hmult hsum _ (Nat.cast_pos.mpr hN)
  simp only [Int.cast_natCast] at hsp
  have hsize : n^14 ≤ sampledIndex F P q := by
    unfold sampledIndex
    exact_mod_cast hmin.trans hl
  exact hsample _ S (primeInts P) (poolPullback P C) hmult _ q hprod
    (Finset.prod_pos hlpos) hprime.pos (poolPullback_sampling P C e hqN hd) hsp _
    (index_card_multiplicative S _ hi) hsize hcost hL hqm le_rfl

end Q484.Quant


