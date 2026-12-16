import Q484.Main.WordFieldSize

namespace Q484.Main
open Q484.Scales Q484.Readout Q484.Smooth Q484.Division Filter Real NumberField

set_option maxHeartbeats 2000000 in
theorem word_arithmetic {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a α c C : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hlt : α < 2*a) (hc : 0 ≤ c) (hC : c < C)
    {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (e : ℕ) (B : ℝ) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let t := U^100
      let R := smoothR (m i)
      let P := precision a (m i) (D i)
      let q := upperQ α (m i) (D i)
      ∀ {F : Type} [Field F] [NumberField F] {n bits : ℕ} {G J : Ideal (𝓞 F)}
        (height : ℝ),
        (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ B*(m i:ℝ)^e →
        n + 1 ≤ U → (U:ℝ) ≤ (m i:ℝ)*R^c →
        (bits:ℝ) ≤ (m i:ℝ)*R^c →
        normalizedLogNorm J ≤ (m i:ℝ)*R^c*log 2 →
        height ≤ P*R^c*log 2 →
        normalizedLogNorm G = 2 * (bits * Real.log 2) +
          (n : ℝ) * (2 * (bits * Real.log 2) + normalizedLogNorm J) →
        Module.finrank ℚ F ≤ m i^(e+1) ∧
        discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≤ P*R^C ∧
        Real.logb 2 (Module.finrank ℚ F : ℝ) +
          Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
          2 * q + t * (discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) + Real.logb 2 3) ≤
          (((Ideal.span {(p : ℤ)}).ramificationIdx' place * (Ideal.span {(p : ℤ)}).inertiaDeg' place : ℕ) : ℝ) /
            (Module.finrank ℚ Base : ℝ) * (P - Real.logb 2 p) ∧
        Real.logb 2 (Module.finrank ℚ F : ℝ) +
          Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
          q + t * (((n+2 : ℕ) : ℝ) * (2 * bits + height / Real.log 2)) ≤ P*R^C := by
  filter_upwards [word_gain_scale h hk ha hα hlt.le hc hC p,
    word_fixed_weight h p place hlt, word_field_size h hk e B] with i hs hw hf
  intro U t R P q F _ _ n bits G J height hfield hn hu hb hj hh hg
  obtain ⟨hdeg,hfee⟩ := hf F hfield
  obtain ⟨hx,hxy,hgain⟩ := hs
  obtain ⟨hd,ha₁,ha₂⟩ := hgain n hn _ hw
  obtain ⟨hd',ha₁',ha₂'⟩ := word_common_denominator (q := q) (t := t) hx hxy
    (hfee.trans hu) hb hj hh hg
  exact ⟨hdeg,hd'.trans hd,ha₁'.trans ha₁,ha₂'.trans ha₂⟩

end Q484.Main
