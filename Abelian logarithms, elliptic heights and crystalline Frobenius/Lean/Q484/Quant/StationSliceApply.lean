import Q484.Quant.StationSliceConditions
namespace Q484.Quant
open Q484.Smooth Q484.Criterion NumberField Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real Q484.Main Q484.Stopping
open Q484.Local Q484.Division Q484.Upper IsDedekindDomain
open scoped Classical NumberField

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
open Q484.Scales Q484.MovingCompare Filter

theorem station_slice_apply (k p l e d m u₀ copies q : ℕ) (B C₀ B₁ C₁ D₁ γ ε accuracy radius a₀ tol entryBound : ℝ)
    (hC : 0 ≤ C₀) (hB₁ : C₀ + 3 ≤ B₁) (htpos : 0 < copies) (hcopies : (copies:ℝ) ≤ (u₀:ℝ)^100)
    (ha₀ : a₀ ≤ (2:ℝ)^(-((u₀:ℝ)^380))) (hentry : 1 ≤ entryBound)
    (hw₀ : (2:ℝ)^(accuracy * radius^(B₁+C₁+2)) + 2 / (2:ℝ)^(m^7) ≤ entryBound)
    (hw₁ : (2:ℝ)^(accuracy * radius^(B₁+C₁+2)) ≤ (2:ℝ)^(m^7))
    (hfield : ∀ f : ℕ, (f:ℝ) ≤ B * ((m^l:ℕ):ℝ)^e → f ≤ m^(l*e+1))
    (hnode : SliceHeightAt ι m u₀ l e d q B C₀ accuracy radius)
    (hemb : SliceEmbAt m u₀ l e copies C₀ B₁ accuracy radius)
    (hh : SliceTraceAt ι p m u₀ l e d q copies (m^7) B B₁ C₁ D₁ accuracy radius γ ε entryBound tol) :
    StationAtScale (ι := ι) (K := K) k p l e d m u₀ copies B C₀ B₁ C₁ D₁ γ ε accuracy radius q a₀ := by
  intro τ U a f x Φ S primes aux D F A _ _ height rows sizeN window places deg State _ _ ops out input term
    Systems I J groups ρ _ _ _ _ _ G _ _ _ _ _ _ hne Z _ _ hover hf hw hw' hdeg hi hs
    P diam delta cmp s cost u len C H scale data ideal hstep hu hlen hdim hgap hideal hdiam' hdelta hplane hY
    imag himag φ χ mult sumSites powSites base hdiam hbase hbaseEq hP hacc hrad hdegree deg₀ coef hdeg₀ hcoef hterm henv coord hc X Y site gap hg0 hg1 he hwidth hrow hX hGap hy
    hφ c matrixCorrection right left hcNorm hRank hCorrection hrightNorm hleftNorm hchain repeatCount hrep ψ mono add nonneg scalar bound
  let r := m^7
  unfold SliceTraceAt at hh
  unfold SliceHeightAt at hnode
  unfold SliceEmbAt at hemb
  have hhnum :=
    hh (F := F) (G := G) (I := Fin groups × (I × J)) (J := Fin ρ) places (rows*window) deg
      (Fintype.card (sliceData height rows sizeN window)) diam delta ideal a₀ hover hf hw hw' hdeg hi
      hdiam.le hdiam' hdelta hplane ha₀ hne
  have hN := hhnum.1
  have htol := hhnum.2.1
  have hγ := hhnum.2.2.1
  have hslack := hhnum.2.2.2.1
  have hprecision := hhnum.2.2.2.2.1
  have ho := hhnum.2.2.2.2.2.1
  have budget := hhnum.2.2.2.2.2.2.1
  have herr := hhnum.2.2.2.2.2.2.2

  have hdisc := hnode (F := F) (I := State) hf places copies htpos hcopies height rows sizeN window _ hN
    ops out input deg₀ coef hdeg₀ hcoef hterm henv radius B₁ rfl
      (by rw [max_eq_right hC]; exact (add_le_add_right (by norm_num : (2:ℝ) ≤ 3) C₀).trans hB₁)
  have hdegF := hfield (Module.finrank ℚ F) ((le_add_of_nonneg_right
    (show 0 ≤ Q484.Division.rootDiscr F from Real.rpow_nonneg (abs_nonneg _) _)).trans hf)
  have pairEstimate := hemb (G := G) places X
    (height := height) (sizeN := sizeN) (rows := rows) (window := window)
    (D := D₁) (gap := gap) hdegF hwidth hrow hX hg0 hGap

  have hfinal := hs P diam delta cmp s cost u len C H γ ε scale data ideal (4 * γ * ((u₀:ℝ)^3)⁻¹ * (rows*window:ℕ)) hstep hu hlen hγ hdim hgap hideal hslack
    ((u₀:ℝ)^2) tol (4*(u₀:ℝ)^102) htol.hD htol.hq' hY imag himag r hprecision φ χ mult sumSites powSites base hdiam hbase ho hbaseEq hP
    radius B₁ C₁ D₁ hacc hrad hdegree hdisc coord hc X Y site gap hg0 hg1 he pairEstimate.1 pairEstimate.2
  exact hfinal _ hy entryBound hentry hw₀ hw₁ hφ c matrixCorrection right left hcNorm hRank hCorrection
    hrightNorm hleftNorm hchain repeatCount hrep ψ mono add nonneg scalar bound le_rfl
    (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using herr)
    htol.htol htol.hsmall htol.size htol.small budget

end Q484.Quant
