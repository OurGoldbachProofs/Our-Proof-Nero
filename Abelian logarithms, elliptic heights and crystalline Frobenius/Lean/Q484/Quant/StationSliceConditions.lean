import Q484.Quant.StationAtScale
namespace Q484.Quant
open Q484.Smooth Q484.Criterion NumberField Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real Q484.Main Q484.Stopping
open Q484.Local Q484.Division Q484.Upper IsDedekindDomain
open scoped Classical NumberField

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
open Q484.Scales Q484.MovingCompare Filter

def SliceHeightAt (ι : Type) [Fintype ι] [DecidableEq ι] (m U l e d q : ℕ) (B C P R : ℝ) : Prop :=
      ∀ {F I : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I],
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m ^ l : ℕ) : ℝ) ^ e →
      ∀ (places : Finset (Ideal (𝓞 F))) (t : ℕ), 0 < t →
      (t : ℝ) ≤ (U : ℝ)^100 →
      ∀ (H rows N s g : ℕ), g ≤ m ^ (1+d+1) →
      ∀ (ops : Ideal (𝓞 F) → Fin (rows*s) × Bool → Matrix I I (MvPolynomial ι F))
        (out : Matrix (sliceEndpoint H rows N s) I F)
        (input : Matrix I (sliceEndpoint H rows N s) F) (d : ℕ) (Hc : ℝ),
      (((rows*s+2)*d : ℕ) : ℝ) ≤ (m : ℝ) * R^C →
      (Hc + Real.log (((Fintype.card I : ℝ)+1) * ((d : ℝ)+1)^Fintype.card ι)) *
        ((rows*s+2 : ℕ) : ℝ) ≤ P * R^C →
      (∀ v ∈ places, ∀ z x y, (ops v z x y).totalDegree ≤ d) →
      (∀ v ∈ places, jointEnvelope (K := F) (fun x =>
        (∃ z i j r, (ops v z i j).coeff r = x) ∨
        (∃ i j r, (MvPolynomial.C (out i j) : MvPolynomial ι F).coeff r = x) ∨
        (∃ i j r, (MvPolynomial.C (input i j) : MvPolynomial ι F).coeff r = x)) Hc) →
      ∀ radius b : ℝ, radius = R → max 0 C + 2 ≤ b →
      ∀ v ∈ places, ∀ n : ι → Fin g,
        let term := sliceMatrix (ops v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C)
        ∀ ht : ∃ j, stationTensor t (term.map (MvPolynomial.eval (fun x => ((n x).val : F)))) j ≠ 0,
        discCost (shiftFraction (q)
          (stationTensor t (term.map (MvPolynomial.eval (fun x => ((n x).val : F))))) ht) ≤
          P * radius ^ (b - 1)

def SliceEmbAt (m U l e copies : ℕ) (C B₁ P R : ℝ) : Prop :=
      ∀ {F G : Type} [Field F] [NumberField F] [Field G] [NumberField G]
        [Algebra G F] [FiniteDimensional G F] [Algebra G ℂ]
        [DecidablePred (pairedProlongation (F := F) G)]
        {Z : Type} [NormedAddCommGroup Z] {J : Type}
        (places : Finset (Ideal (RingOfIntegers F)))
        (X : Ideal (RingOfIntegers F) → J → (F →ₐ[ℚ] ℂ) → Z)
        {height rows sizeN window : ℕ} {D gap : ℝ},
        Module.finrank ℚ F ≤ m^(l*e+1) → height * sizeN ^ rows ≤ 2^U →
        rows * window ≤ U →
        (∀ v ∈ places, ∀ i σ, ‖X v i σ‖ + 1 ≤ 2^(P * R^C)) →
        0 ≤ gap → gap ≤ 2^(-(P * R^D)) →
        (∀ v ∈ places, ∀ i, (∑ σ ∈ Finset.univ.filter (fun σ => ¬ pairedProlongation (F := F) G σ),
          Real.sqrt (Fintype.card (StationStreams (rows*window)
            (Fintype.card (sliceData height rows sizeN window)) copies)) * ‖X v i σ‖ ^ copies) ≤
          (2 : ℝ) ^ (P * R^(B₁-1))) ∧
        (∀ v ∈ places, ∀ i, (∑ σ ∈ Finset.univ.filter (pairedProlongation (F := F) G),
          Real.sqrt (Fintype.card (StationStreams (rows*window)
            (Fintype.card (sliceData height rows sizeN window)) copies)) *
            (copies * gap * (‖X v i σ‖ + 1) ^ copies)) ≤
          (2 : ℝ) ^ (-(P * R^D) + 2 * P * R^(B₁-1)))

def SliceTraceAt (ι : Type) [Fintype ι] [DecidableEq ι] (p m U l e d q t r : ℕ) (B B₁ C₁ D₁ P R γ ε entry tol : ℝ) : Prop :=
      ∀ {F G I J : Type} [Field F] [NumberField F] [Field G] [NumberField G]
        [Algebra G F] [FiniteDimensional G F] [Algebra G ℂ] [Fintype I] [Fintype J]
        (places : Finset (Ideal (RingOfIntegers F))) (b deg width : ℕ)
        (diam delta ideal x : ℝ),
        (∀ v ∈ places, v.IsPrime ∧ v.LiesOver (Ideal.span {(p : ℤ)})) →
        (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m ^ l : ℕ) : ℝ)^e →
        0 < width → 2^b * width ≤ 2^(U/2) → deg ≤ m^d →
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
          rows * (2 * (count * (2 * (2 * (r:ℝ) + 1))^degree) / (2:ℝ)^(m))
        Nonempty T →
        N ≤ m^(1+d+1) ∧
        DiscTolerance (m) (q) b width t ideal diam tol (4*(U:ℝ)^102) ∧
        0 ≤ γ ∧ ε + (1 + 2 * γ) * ε + 4 * γ * ((U:ℝ)^3)⁻¹ * b ≤ γ / 2 ∧
        m ≤ r*degree ∧
        diam * (log (Fintype.card (PairedIndex r degree T)) / log 2) ≤ (U:ℝ)^2 ∧
        1 + delta * (log 3 / log 2) + (U:ℝ)^2 < (t:ℝ) * γ / 2 ∧
        x + (∑ _v ∈ places, ∑ _i : ι → Fin N, discTraceError P (R) B₁ C₁ D₁) +
          tail ≤ tol

end Q484.Quant
