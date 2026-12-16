import Q484.Quant.StationCommon
import Q484.Quant.Exclusion

namespace Q484.Quant
open NumberField IsDedekindDomain Q484.Criterion Q484.Readout Q484.Division Q484.Local Q484.Smooth
open Q484.Scales Q484.Tensor Q484.Main Q484.Stopping Q484.Upper Filter Real
open scoped Classical NumberField

local instance stationLayerMaximal (p : ℕ) [hp : Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).IsMaximal := intPrime_isMaximal hp.out

theorem QuantitativeInput.station_layer {Base : Type} [Field Base] [NumberField Base]
    {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    [Nonempty ι] {r u : ℕ} {E : ℝ} {x : ι → K} (z : QuantitativeInput r u E x) (hr : 0 < r) (τ : ℂ) (U₀ : Matrix ι ι ℂ)
    (p : ℕ) [hp : Fact p.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {m D : ℕ → ℕ} (h : PaperScale m D) 
    {a : ℝ} (ha : 0 < a) (l e : ℕ) (B c : ℝ)
    {C₀ C₁ : ℝ} (hC : 0 ≤ C₀) (hc₁ : 0 ≤ C₁)
    {good : ℕ → Prop} (hg : ∃ᶠ i in atTop, good i) :
    let k := Fintype.card ι * r
    let α := z.θ*a/2
    ∃ᶠ i in atTop, good i ∧
      let P := precision ((a+α)/2) (m i) (D i)
      let q := upperQ α (m i) (D i)
      let U := auxU k (m i)
      let copies := U^100
      let γ := (sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2
      (∀ deg : ℕ, deg ≤ m i^2 → copies * ((0+1)*deg) + 1 ≤ m i^4) ∧
      (106 + 8 * Real.log p ≤ smoothR (m i) ∧
        ∀ b : ℕ, b ≤ U → ((b+2 : ℕ) : ℝ) ≤ smoothR (m i)) ∧
      (∀ n g : ℕ, n ≤ 2^U → g ≤ m i^2 →
        Real.log (((n : ℝ)+1) * ((g : ℝ)+1)^Fintype.card ι) ≤ m i) ∧
      (1 ≤ (m i:ℝ) ∧ (m i:ℝ) ≤ P ∧
        ∀ (bits : ℕ) (mass : ℝ), (bits:ℝ) ≤ mass →
          2*mass ≤ (m i:ℝ) * smoothR (m i)^c → (bits:ℝ) ≤ P) ∧
      (2 ≤ smoothR (m i) ∧
        ∀ b g : ℕ, ((b+2 : ℕ):ℝ) ≤ smoothR (m i) →
        (g:ℝ) ≤ m i * smoothR (m i)^(C₀-2) →
        ((b+2)*g : ℕ) ≤ m i ^ 2 ∧
        (((b+2)*g : ℕ):ℝ) ≤ m i * smoothR (m i)^C₀) ∧
      StationAtScale (ι := ι) (K := K) k p l e 2 (m i) U copies B C₀ (C₀+3) C₁ (C₀+3+C₁+4) γ
        ((U:ℝ)^100)⁻¹ P (smoothR (m i)) q ((2:ℝ)^(-((U:ℝ)^380))) ∧
      ∀ {F Row Drow : Type} [Field F] [NumberField F] [Algebra Base F]
        [AddCommGroup Row] [Nonempty Row] [Fintype Row] [DecidableEq Row]
        [Fintype Drow] [DecidableEq Drow] [Nonempty Drow]
        {C : Type} [NormedField C] [CompleteSpace C] [Algebra Base C],
      JointGridAt (F := F) (Row := Row) (Drow := Drow) (C := C) τ U₀ (z.a i) (MvPolynomial.map (algebraMap ℤ ℚ) (z.f i)) x (z.form i) p place
        B c P l e q U copies (m i) := by
  have hbase := station_common τ U₀ x z.a (fun i => MvPolynomial.map (algebraMap ℤ ℚ) (z.f i)) z.form
    p place h (Nat.mul_pos Fintype.card_pos hr) ha z.ht z.ht' l e 2 B c hC (le_refl (C₀+3)) hc₁
    (by linarith : C₀+3+C₁+3 < C₀+3+C₁+4) hg
  have hnodes : ∀ᶠ i in atTop, ∀ deg : ℕ, deg ≤ m i^2 →
      auxU (Fintype.card ι * r) (m i)^100 * ((0+1)*deg) + 1 ≤ m i^4 := by
    filter_upwards [h.m_top.eventually (eventually_ge_atTop 2),
      h.m_top.eventually (U_pos (Fintype.card ι * r)), aux_degree_eventually h (Fintype.card ι * r)]
      with i hm hu hu'
    intro deg hd
    apply grid_degree_succ (e := 1+2) hm
    rw [pow_add, pow_one, zero_add, one_mul]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right hu (by decide : 100 ≤ 110)).trans hu') hd
  exact (hbase.and_eventually hnodes).mono fun _ hi => ⟨hi.1.1, hi.2, hi.1.2⟩

end Q484.Quant
