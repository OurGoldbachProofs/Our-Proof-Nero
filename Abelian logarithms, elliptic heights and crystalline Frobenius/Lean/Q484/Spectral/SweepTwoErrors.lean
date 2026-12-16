import Q484.Spectral.SweepEntry
import Q484.Spectral.SweepCommonRate
import Q484.Spectral.SweepChainMoment

namespace Q484.Spectral
open Real

/-- Choose one randomization for the whole array. Both errors satisfy
the same precision parameter as in ATG 6.1. -/
theorem sweepTwoErrors {Ω ι κ I : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (R N b q : ℕ)
    (ε l u C A : ℝ) (he : 0 ≤ ε) (hq : 0 < q)
    (hu : (b : ℝ) / (b + (q : ℝ)) < u)
    (hr : (2 : ℝ)^(-l) * (1+3*ε) < 1)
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
        (∑ i ∈ s, (c w x y i : ℝ) * sweepKept l u (E w x y i) (Z w x y i) (G w x y i)) +
          2 ^ ⌈rate * N⌉₊ * (p : ℝ) + (z : ℝ) / 2 ^ (b * (R*N)) ∧
        |(z : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-rate * N) := by
  intro rate
  obtain ⟨w,hw⟩ := sweepSelection ε l A he V (fun e _ => (chain e).bound ha)
  have hd : 0 ≤ u*q-(1-u)*b := by
    linarith [(div_lt_iff₀ (by positivity : 0 < (b : ℝ) + q)).mp hu]
  obtain ⟨hs,hk⟩ := (sweep_common_rate b q u _ C hq hu
    (by positivity) hr).2 R N A hc
  rw [← Nat.cast_mul] at hk
  refine ⟨w, fun x y => ?_⟩
  obtain ⟨p,z,hp,hz⟩ := sweepEntryErrors s (c w x y) (E w x y) (Z w x y)
    (G w x y) l u b q hd (hE w x y) (hZ w x y) (hG w x y)
    V w x y (matchV w x y) _ ((hw x y).trans hs)
  generalize heq : ⌈(u*q-(1-u)*b) * ((R*N : ℕ) : ℝ)⌉₊ = k at hp hk
  refine ⟨2 ^ (k - ⌈rate * N⌉₊) * p, z, ?_, hz⟩
  rw [hp, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← mul_assoc ((2:ℝ)^⌈rate * N⌉₊) _ (p : ℝ), ← pow_add,
    Nat.add_sub_of_le hk]

end Q484.Spectral

