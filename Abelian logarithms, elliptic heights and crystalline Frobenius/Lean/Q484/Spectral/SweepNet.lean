import Q484.Spectral.SweepTwoErrors
import Q484.Spectral.SweepFactor
import Q484.Spectral.SweepThresholdRates

namespace Q484.Spectral
open Real Finset
noncomputable section
variable {n : ℕ} {C I H : Type} [Fintype C] [Fintype I]

def sweepPatternEntry (e : Fin n ≃ C × I) (s : Finset H) (c : H → ℤ)
    (E Z G : H → Fin n → ℝ) (p : C → Fin 3 → Fin (Fintype.card I+1)) : ℝ :=
  ∑ h ∈ s, (c h : ℝ) * ∏ j, ∑ x ∈ sweepLocalWords I (p j),
    sweepLocalTerm e (E h) (Z h) (G h) j x

theorem sweepKept_signed (e : Fin n ≃ C × I) (l u : ℝ) (s : Finset H)
    (c : H → ℤ) (E Z G : H → Fin n → ℝ) :
    (∑ h ∈ s, (c h : ℝ) * sweepKept l u (E h) (Z h) (G h)) =
      ∑ p ∈ (sweepWords (C := C) (I := I) l u).image sweepMultiplicity,
        sweepPatternEntry e s c E Z G p := by
  simp only [sweepKept_factor e, Finset.mul_sum]
  exact Finset.sum_comm

theorem sweepNetworkErrors {X Y : Type} [Fintype X] [Fintype Y] {Ω ι κ I : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (R N b q : ℕ)
    (e : Fin (R*N) ≃ X × Y) (ε l u C A : ℝ) (he : 0 ≤ ε) (hq : 0 < q)
    (hu : (b : ℝ) / (b + (q : ℝ)) < u)
    (hl : log (1+3*ε) / log 2 < l)
    (ha : (Fintype.card κ : ℝ) ≤ 2 ^ A) (hc : A ≤ C * N)
    (V : Finset (Fin (R*N)) → Ω → Matrix ι κ ℂ)
    (chain : ∀ e, SweepChain κ ε (V e) e.card (R*N-e.card))
    (s : Finset I) (c : Ω → ι → κ → I → ℤ)
    (E Z G : Ω → ι → κ → I → Fin (R*N) → ℝ)
    (hE : ∀ w x y i, i ∈ s → ∀ j, ∃ a : ℤ, E w x y i j = (a : ℝ) / 2 ^ b)
    (hZ : ∀ w x y i, i ∈ s → ∀ j, ∃ a : ℤ, Z w x y i j = (a : ℝ) / 2 ^ b)
    (hG : ∀ w x y i, i ∈ s → ∀ j, ∃ a : ℤ, G w x y i j = 2 ^ q * (a : ℝ))
    (matchV : ∀ w x y e, V e w x y =
      (maskedEntry s (c w x y) (E w x y) (Z w x y) (G w x y) e : ℂ)) :
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C R
    ∃ w, ∀ x y, ∃ p z : ℤ,
      (∑ i ∈ s, (c w x y i : ℝ) * ∏ j, (E w x y i j + (Z w x y i j + G w x y i j))) =
        (∑ p ∈ (sweepWords (C := X) (I := Y) l u).image sweepMultiplicity, sweepPatternEntry e s (c w x y) (E w x y) (Z w x y) (G w x y) p) +
          2 ^ ⌈rate * N⌉₊ * (p : ℝ) + (z : ℝ) / 2 ^ (b * (R*N)) ∧
        |(z : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-rate * N) := by
  have h := sweepTwoErrors R N b q ε l u C A he hq hu
    (sweep_threshold_factor he hl).2 ha hc V chain s c E Z G hE hZ hG matchV
  simpa only [sweepKept_signed e] using h

end
end Q484.Spectral

