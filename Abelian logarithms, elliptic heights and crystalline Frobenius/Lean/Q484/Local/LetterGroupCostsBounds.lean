import Q484.MovingCompare.GroupedLettersBounds
import Q484.Local.WaveSupport

namespace Q484.Local
open Q484.MovingCompare Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField

set_option maxHeartbeats 2400000 in
theorem letterGroupCostsBounds {F G I D V S : Type} [Fintype S] [Field F] [NumberField F]
    [DecidableEq G] [Fintype G] [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I]
    (fw : complexBallApproximation F)
    (t : G → ℕ) (T B c : ℕ) (ht : ∀ g, t g ≤ T)
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (H : ℝ) (hh : 0 ≤ H)
    (hc : ∀ g l, (bad g l).card ≤ c)
    (hb : ballThreshold F + T * H ≤ B * Real.log 2)
    (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V F))
    (hrow : ∀ g i, jointEnvelope (K := F)
      (fun z => ∃ u k r d, (raw u g (i,k) (i,r)).coeff d = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hcinf : ∀ g l, (bad' g l).card ≤ c)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (reg : ∀ g (l : FinitePlace F) u d i, i ∉ bad g l → ∀ k r,
      l ((raw u g (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ g (l : InfinitePlace F) u d i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((T : ℝ)+1)^c * (((T : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax)
    {Ξ : Type} (letter : Ξ → S) (degree : Ξ → V →₀ ℕ) :
    let Z := fun i => (sumGrid idx (raw (letter i))).map (fun p => p.coeff (degree i))
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix I I F, (1 - U).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      jointEnvelope (fun z => ∃ i j k, (Z i * U) j k = z) height ∧
      (∀ (w : FinitePlace F) i j k, w ((Z i * U) j k) ≤
        max (w ((2 : F)^B))⁻¹ ((2:ℝ)^b w * (w ((T.factorial : F)^c))⁻¹)) ∧
      (∀ (w : InfinitePlace F) i j k, ‖w.embedding ((Z i * U) j k)‖ ≤
        (2:ℝ)^aa w + c * (((T:ℝ)+1)^c * ((2:ℝ)^aa w * ((T:ℝ)+1)^c + 1))) ∧
      ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ normalizedLogNorm J ≤ height ∧
      (∀ i j k, IdealClears J ((Z i * U) j k)) ∧
      ∀ {n l length : ℕ} {x budget bound : ℝ} (digits : Fin (n*l) × Bool → ℤ → List Ξ),
        (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t u).length ≤ length) →
        ((Fintype.card I : ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^length ≤ bound →
        (length : ℝ) * height ≤ budget * Real.log 2 →
        Nonempty (WordSize (n := n) (l := l) x (fun i => Z i * U) digits budget bound) := by
  let arr := fun g (u : S) => raw u g
  choose r badf hcf hs htwo hone hreg using
    (fun g => waveSupport (arr g) B c b hb₀ (bad g) (hc g) (reg g))
  exact grouped_letters_bounds fw t T B c ht r badf bad'
    (fun g => waveMf (arr g)) (fun g => waveMa (arr g))
    (fun g => waveF (arr g)) (fun g => waveA (arr g)) H hh hcf hs htwo hone
    (fun g l _ => rowMf_value (waveSamples (arr g)) l)
    (fun g l => rowMaximum_one (waveSamples (arr g)) l)
    (fun g l => zero_lt_one.trans_le (rowMaximum_one (waveSamples (arr g)) l))
    (fun g l _ => wave_hf (arr g) l) (fun g => wave_ha (arr g))
    (fun g i => waveRowCost (arr g) i H (hrow g i) (r g)) hb idx raw b aa hcinf block
    (fun g => wave_full_f (arr g)) hreg (fun g => wave_full_a (arr g)) reg'
    A Hbudget hA hcst hb₀ haa hbudget aMax hmax letter degree

end Q484.Local
