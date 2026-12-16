import Q484.Spectral.LatticeNetwork
import Q484.Spectral.SweepRealizes

namespace Q484.Spectral
open Real Finset
open scoped Classical
noncomputable section
attribute [local instance] LatticePorts.positive

variable {r R N : ℕ} {g : Fin r → ℝ} {J : Type} [Fintype J]
    (D : J → LatticePorts r R g)
variable {Ω L : Type} [Fintype L]
    (draw : Ω → PortShuffle D)
    (sgnBits : Ω → latticeInputs D → latticeWords D → latticeLegs D → L → Bool)
    (E Z G : Ω → latticeFillings D → Fin (R*N) → ℝ)

set_option maxHeartbeats 800000 in
theorem latticeRealizedNetwork (b q : ℕ) (e : Fin (R*N) ≃ (Fin r → Fin R) × Fin (R^3))
    (ε l u C A : ℝ) (he : 0 ≤ ε) (hq : 0 < q)
    (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (ha : (Fintype.card (latticeInputs D) : ℝ) ≤ 2 ^ A) (hc : A ≤ C * N)
    (chain : SweepRealizes ε Finset.card (fun s => R*N-s.card)
      (latticeMatrix D draw sgnBits E Z G))
    (hE : ∀ w i j, ∃ a : ℤ, E w i j = (a : ℝ) / 2 ^ b)
    (hZ : ∀ w i j, ∃ a : ℤ, Z w i j = (a : ℝ) / 2 ^ b)
    (hG : ∀ w i j, ∃ a : ℤ, G w i j = 2 ^ q * (a : ℝ))
    (split : ∀ w (i : latticeFillings D) j, latticeCellY D i.2.1 i.2.2 ((e j).2,(e j).1) =
      ((E w i j + (Z w i j + G w i j) : ℝ) : ℂ)) :
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C R
    ∃ w, ∀ (x : latticeOutputs D) (y : latticeInputs D), ∃ p z : ℤ,
      latticeRawContraction (shuffledPorts D (draw w)) (sgnBits w) y x =
        (((∑ t ∈ (sweepWords (C := Fin r → Fin R) (I := Fin (R^3)) l u).image sweepMultiplicity,
          sweepPatternEntry e univ (latticeSignedCoeff (shuffledPorts D (draw w)) (sgnBits w) x y)
            (E w) (Z w) (G w) t) +
          2 ^ ⌈rate * N⌉₊ * (p : ℝ) + (z : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
        |(z : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-rate * N) := by
  intro rate
  obtain ⟨W,fin,ne,decode,hchain⟩ := chain
  obtain ⟨w,hw⟩ := latticeNetwork D (fun z => draw (decode z)) (fun z => sgnBits (decode z))
    (fun z => E (decode z)) (fun z => Z (decode z)) (fun z => G (decode z))
    b q e ε l u C A he hq hu hl ha hc hchain
    (fun z => hE (decode z)) (fun z => hZ (decode z)) (fun z => hG (decode z))
    (fun z => split (decode z))
  exact ⟨decode w,hw⟩

end
end Q484.Spectral
