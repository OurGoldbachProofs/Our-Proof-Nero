import Q484.Quant.SelectedTraceScale
import Q484.Quant.DivisionCost
import Q484.Quant.DiscPlaces
import Q484.Quant.DiscEmbeddingStation
import Q484.Quant.DiscWidth
import Q484.Quant.PlaneTolerance
import Q484.Quant.DiscEntryScale
import Q484.Quant.DiscCardBudget

namespace Q484.Quant
open Q484.Criterion Q484.Scales Q484.MovingCompare Q484.Spectral Q484.Tensor Filter Real NumberField
open scoped Classical

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem actual_trace_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a θ : ℝ} (ha : 0 < a) (ht : 0 < θ) (ht' : θ < 1) {C : ℝ} (hC : 0 ≤ C) (B : ℝ) (l : ℕ)
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal] (hp₀ : Ideal.span {(p : ℤ)} ≠ ⊥)
    (d e : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    {B₁ C₁ D₁ : ℝ} (hb : 0 < B₁) (hc : 0 ≤ C₁) (hd : B₁+C₁+3 < D₁) :
    let α := θ*a/2
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let t := U^100
      let r := (m i)^7
      let entry := (2:ℝ)^((m i)^4)
      let γ := (sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2
      let ε := ((U:ℝ)^100)⁻¹
      let P := precision ((a+α)/2) (m i) (D i)
      let tol := (2:ℝ)^(-((U:ℝ)^350))
      (2:ℝ)^(P * smoothR (m i)^(B₁+C₁+2)) + 2 / (2:ℝ)^r ≤ entry ∧
      (2:ℝ)^(P * smoothR (m i)^(B₁+C₁+2)) ≤ (2:ℝ)^r ∧
      ChangedNumbers U t (m i) (D i) a α ((m i:ℝ) * smoothR (m i)^C) ∧
      ∀ {F G I J : Type} [Field F] [NumberField F] [Field G] [NumberField G]
        [Algebra G F] [FiniteDimensional G F] [Algebra G ℂ] [Fintype I] [Fintype J]
        (places : Finset (Ideal (RingOfIntegers F))) (b deg width : ℕ)
        (diam delta ideal x : ℝ),
        (∀ v ∈ places, v.IsPrime ∧ v.LiesOver (Ideal.span {(p : ℤ)})) →
        (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m i ^ l : ℕ) : ℝ)^e →
        0 < width → 2^b * width ≤ 2^(U/2) → deg ≤ m i^d →
        Fintype.card I + Fintype.card J ≤ 2^(2*U) →
        0 ≤ diam → diam ≤ U →
        delta ≤ (U:ℝ)^2 →
        (let z := (t:ℝ) * ideal + diam * (t * (3 * (b:ℝ) + 2 * (log width / log 2)))
         0 ≤ z ∧ z ≤ (U:ℝ)^102) →
        x ≤ (2:ℝ)^(-((U:ℝ)^380)) →
        let N := t*((0+1)*deg)+1
        let T := ↥places × (ι → Fin N) × (F →ₐ[G] ℂ)
        let degree := 1 + t*(2+2*b)
        let rows := Real.sqrt (Fintype.card (StationStreams b width t))
        let count := (Fintype.card T : ℝ) * (Fintype.card (StationPath b I (I ⊕ J)) : ℝ)^t
        let tail := rows * (2 * (count * ((degree:ℝ) * (2 / (2:ℝ)^r) * entry^degree))) +
          rows * (2 * (count * (2 * (2 * (r:ℝ) + 1))^degree) / (2:ℝ)^(m i))
        Nonempty T →
        N ≤ m i^(1+d+1) ∧
        DiscTolerance (m i) (upperQ α (m i) (D i)) b width t ideal diam tol (4*(U:ℝ)^102) ∧
        0 ≤ γ ∧ ε + (1 + 2 * γ) * ε + 4 * γ * ((U:ℝ)^3)⁻¹ * b ≤ γ / 2 ∧
        m i ≤ r*degree ∧
        diam * (log (Fintype.card (PairedIndex r degree T)) / log 2) ≤ (U:ℝ)^2 ∧
        1 + delta * (log 3 / log 2) + (U:ℝ)^2 < (t:ℝ) * γ / 2 ∧
        x + (∑ _v ∈ places, ∑ _i : ι → Fin N, discTraceError P (smoothR (m i)) B₁ C₁ D₁) +
          tail ≤ tol := by
  intro α
  let E := l*e+1
  let L := 1+d+1
  have hα : 0 < α := by unfold α; positivity
  have hsα : α ≤ a := by unfold α; nlinarith [mul_lt_mul_of_pos_right ht' ha]
  filter_upwards [selected_trace_scale h hk ha ht ht' C 7 1
      (E+(L*Fintype.card ι+E)) E L (Fintype.card ι) hb hc hd,
    changed_precision_profile h hk hα hsα C, disc_card_budget h hk L E 4 380 ι, aux_degree_eventually h k,
    disc_station_degree h l e B,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    disc_entry_scale h ((a+α)/2) (B₁+C₁+2), h.m_top.eventually (eventually_ge_atTop 2)]
    with i hs hcost hcard hu hB hR hentry hm1
  intro U t r entry γ ε P tol
  obtain ⟨hn,_,_,herr⟩ := hs
  have hentry' : entry ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num)
    (Nat.pow_le_pow_right (show 1 ≤ m i by omega) (show 4 ≤ 7 by decide))
  refine ⟨hentry,?_,hn,?_⟩
  · exact le_trans (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2 / (2:ℝ)^r)) (hentry.trans hentry')
  intro F G I J _ _ _ _ _ _ _ _ _ places b deg width diam delta ideal x
    hover hfield hw' hwidth hdeg0 hi hdiam hdu hdelta hplane hx
    N T degree rows count tail hne
  obtain ⟨hb',_,hw,_⟩ := disc_width_of_card hw' hwidth
  have hm : (m i:ℝ) ≤ (m i:ℝ) * smoothR (m i)^C :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hR hC)
  have hp := disc_places p F hp₀ places hover
  have hf : Module.finrank ℚ F ≤ m i^E :=
    hB _ ((le_add_of_nonneg_right
      (show 0 ≤ Q484.Division.rootDiscr F from Real.rpow_nonneg (abs_nonneg _) _)).trans hfield)
  let _ : Nonempty T := hne
  have hu8 : 8 ≤ (U:ℝ) := hn.hu
  have h8 : 8 ≤ U := by exact_mod_cast hu8
  have hN : N ≤ m i^L := by
    unfold L N
    apply grid_degree_succ hm1
    rw [pow_add, pow_one, zero_add, one_mul]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by omega : 0 < U) (show 100 ≤ 110 by decide)).trans hu) hdeg0
  have htol := disc_tolerance_of_profile hcost hm hw' hplane
  have hbu : (b:ℝ) ≤ U := by exact_mod_cast hb'
  obtain ⟨hγ,hslack⟩ := stationSlack hu8 hbu (γ := γ) rfl
  have hbudget : 1 + delta * (log 3 / log 2) + (U:ℝ)^2 < (t:ℝ)*γ/2 := by
    unfold t
    rw [Nat.cast_pow]
    exact disc_square_budget hu8 hdelta
  obtain ⟨hprecision,ho,htail⟩ := hcard (G:=G) (I:=I) (J:=J) places b t 0 deg width entry diam
    hp hf hb' le_rfl hN hw hi (by unfold entry; positivity) le_rfl hdiam hdu hne
  exact ⟨hN,htol,hγ,hslack,hprecision,ho,hbudget,
    herr ι _ places N (hp.trans hf) hN le_rfl x tail hx htail⟩

end Q484.Quant








