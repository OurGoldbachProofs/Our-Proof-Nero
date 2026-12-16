import Q484.Local.GroupedWave
import Q484.Local.GroupArch
import Q484.Local.GroupDenominator
import Q484.Local.WaveSupport

namespace Q484.Local
open Q484.Tensor Q484.Smooth MvPolynomial NumberField IsDedekindDomain
open scoped NumberField

set_option maxHeartbeats 2200000 in
theorem rawWave {F I V G D : Type} [DecidableEq G] [Fintype G] [DecidableEq D] [Fintype D] {m₀ s₀ : ℕ} (y : ℝ) [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (s : Finset (Ideal (𝓞 F))) (K : ↥s → Type) [∀ v, NormedField (K v)]
    [∀ v, Algebra F (K v)]
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (K v)] (H P : ℝ)
    (dense : ∀ v, DenseRange (algebraMap F (K v))) (fw : fullBallApproximation F)
    (prime : ↥s → HeightOneSpectrum (𝓞 F))
    (compatible : ∀ v (a : F), ‖algebraMap F (K v) a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (Ashift : (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I F)
    (π : Ideal (𝓞 F) → Equiv.Perm I)
    (t : G → ℕ) (T B c : ℕ) (ht : ∀ g, t g ≤ T)
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))

    (Hrow : ℝ) (hh : 0 ≤ Hrow)
    (hc : ∀ g l, (bad g l).card ≤ c)
    (hb : ballThreshold F + T * Hrow ≤ B * Real.log 2)
    (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V F))
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hrow : ∀ g i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain m₀ s₀ y, ∃ k r d,
      (raw u.1.1 u.1.2 g (i,k) (i,r)).coeff d = z) Hrow)
    (hcinf : ∀ g l, (bad' g l).card ≤ c)
    (block : ∀ g (u : waveDomain m₀ s₀ y) (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u.1.1 u.1.2 g i j = 0)
    (reg : ∀ g (l : FinitePlace F) (u : waveDomain m₀ s₀ y) d i, i ∉ bad g l → ∀ k r,
      l ((raw u.1.1 u.1.2 g (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ g (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) d i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding ((raw u.1.1 u.1.2 g (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l) 
    (degree : ℕ) (hdeg : ∀ (u : waveDomain m₀ s₀ y) g i j, (raw u.1.1 u.1.2 g i j).totalDegree ≤ degree)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((T : ℝ) + 1)^c * (((T : ℝ) + 1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb' : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ r, coefficientCost r b aa ≤ Hbudget)
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix I I (K v)) (x : ∀ v, V → K v)
    (M : ℝ) (hsmall : (2 : ℝ) ^ (-40 * P) ≤ ((2 : ℝ)^M)) (hH : 0 ≤ H) (hsize : ((2 : ℝ)^M) ≤ (2 : ℝ) ^ H)
    (hR : (2 : ℝ)^M * max 1 ((T.factorial : ℝ)^c * (2 : ℝ)^B) ≤ (2 : ℝ)^H) :

    let total := fun q z => sumGrid idx (raw q z)
    let shift := fun v i z => waveShear (π v) (total i z)
    let σ := fun v => algebraMap F (K v)
    let sample := fun (v : ↥s) (u : waveDomain m₀ s₀ y) => (shift v.val u.1.1 u.1.2).map (MvPolynomial.map (σ v))
    (∀ v (u : waveDomain m₀ s₀ y) i j, ‖σ v (Ashift u.1.1 u.1.2 i j)‖ ≤ ((2 : ℝ)^M)) →
    (∀ v (u : waveDomain m₀ s₀ y) i j, ‖(original v u - (sample v u).map (eval (x v))) i j‖ ≤ (2 : ℝ) ^ (-40 * P)) →
    (∀ v (u : waveDomain m₀ s₀ y) i j, ‖original v u i j‖ ≤ (2 : ℝ)^M) →

    ∃ U : Matrix I I F, (1 - U).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
    let correction := fun v (_ : Fin (m₀*s₀) × Bool) (_ : ℤ) => waveShear (π v) U
    let corr := fun (v : ↥s) (u : waveDomain m₀ s₀ y) => (correction v.val u.1.1 u.1.2).map (σ v)
    let E := fun (v : ↥s) (u : waveDomain m₀ s₀ y) => (Ashift u.1.1 u.1.2).map (σ v) - original v u +
      (sample v u).map (eval (x v)) * (1 - corr v u)
    let L := Real.log p / Real.log 2
    let e := ⌈H / L⌉₊
    let m := 2 * e + ⌈40 * P / L⌉₊ + 1
    ∃ lift : Ideal (𝓞 F) → (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I F,
      (∀ (v : ↥s) (u : waveDomain m₀ s₀ y) i j, (MvPolynomial.map (σ v) ((shift v.val u.1.1 u.1.2 * (correction v.val u.1.1 u.1.2).map C + (lift v.val u.1.1 u.1.2).map C : Matrix I I (MvPolynomial V F)) i j)).totalDegree ≤ degree) ∧
      (∀ (v : ↥s) (t : Fin (m₀*s₀) × Bool) (z : ℤ), |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → ∀ i j,
        localPair ((2 : ℝ)^M) ((2 : ℝ)^(-40*P)) (σ v (Ashift t z i j))
          (eval (x v) (((shift v.val t z).map (MvPolynomial.map (σ v)) *
            ((correction v.val t z).map (σ v)).map C + ((lift v.val t z).map (σ v)).map C :
            Matrix I I (MvPolynomial V (K v))) i j))) ∧
      (∀ (v : ↥s) (t : Fin (m₀*s₀) × Bool) (z : ℤ), |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → ∀ i j,
        (MvPolynomial.map (σ v) (shift v.val t z i j)).totalDegree ≤ degree) ∧
      (∀ v t z, ¬ |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → lift v t z = 0) ∧
      let lift := fun v (u : waveDomain m₀ s₀ y) => lift v u.1.1 u.1.2
      ∃ D : Ideal (𝓞 F), D = Ideal.span {(↑(p ^ (2 * e)) : 𝓞 F)} ∧ D ≠ ⊥ ∧
      normalizedLogNorm D = (2 * (e : ℝ)) * Real.log p ∧
      (∀ (v : ↥s) (u : waveDomain m₀ s₀ y) i j, IdealClears D (lift v.val u i j)) ∧
      (∀ (v : ↥s) (u : waveDomain m₀ s₀ y) i j (τ : F →+* ℂ), ‖τ (lift v.val u i j)‖ ≤
        ((E v u).rank : ℝ) * (Real.exp (ballThreshold F) * (p : ℝ) ^ m / (p : ℝ) ^ e) ^ 2) ∧
      (∀ (v : ↥s) (u : waveDomain m₀ s₀ y), ((lift v.val u).map (σ v)).rank ≤ (E v u).rank) ∧
      (∀ (v : ↥s) (u : waveDomain m₀ s₀ y) i j, localPair ((2 : ℝ)^M) ((2 : ℝ) ^ (-40 * P)) (σ v (Ashift u.1.1 u.1.2 i j))
        (eval (x v) ((sample v u * (corr v u).map C +
          ((lift v.val u).map (σ v)).map C : Matrix I I (MvPolynomial V (K v))) i j))) ∧
      jointEnvelope (K := F) (fun z => ∃ v : ↥s, ∃ u : waveDomain m₀ s₀ y, ∃ i j d,
        ((shift v.val u.1.1 u.1.2 * (correction v.val u.1.1 u.1.2).map C + (lift v.val u).map C :
          Matrix I I (MvPolynomial V F)) i j).coeff d = z)
        ((B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 + (2 * (e : ℝ) * Real.log p + Real.log (max 1
          ((Fintype.card I : ℝ) * (Real.exp (ballThreshold F) * (p : ℝ) ^ m / (p : ℝ) ^ e) ^ 2))) +
          Real.log 2) ∧
      (∀ (v : ↥s) (u : waveDomain m₀ s₀ y) i j, (MvPolynomial.map (σ v) (shift v.val u.1.1 u.1.2 i j)).totalDegree ≤ degree) ∧
      ∀ (v : ↥s) (u : waveDomain m₀ s₀ y), ((shift v.val u.1.1 u.1.2 * (correction v.val u.1.1 u.1.2).map C +
        (lift v.val u).map C).map (MvPolynomial.map (σ v))) =
          sample v u * (corr v u).map C + ((lift v.val u).map (σ v)).map C := by
  classical
  letI := Fintype.ofFinite (waveDomain m₀ s₀ y)
  let arr := fun g (u : waveDomain m₀ s₀ y) => raw u.1.1 u.1.2 g
  choose r badf hcf hs htwo hone hreg using
    (fun g => waveSupport (arr g) B c b hb' (bad g) (hc g) (reg g))
  obtain ⟨hu, hl⟩ := group_arch_bounds t T c ht bad' hcinf
  exact groupedWave y s K ultra p H P dense fw prime compatible Ashift π t T B c ht r
    badf bad' (fun g => waveMf (arr g)) (fun g => waveMa (arr g))
    (fun g => waveF (arr g)) (fun g => waveA (arr g)) Hrow
    ((T.factorial : ℝ)^c * (2 : ℝ)^B) hh hcf hs htwo hone
    (fun g l _ => rowMf_value (waveSamples (arr g)) l)
    (fun g l => rowMaximum_one (waveSamples (arr g)) l)
    (fun g l => zero_lt_one.trans_le (rowMaximum_one (waveSamples (arr g)) l))
    (fun g l _ => wave_hf (arr g) l) (fun g => wave_ha (arr g))
    (fun g i => waveRowCost (arr g) i Hrow (hrow g i) (r g)) hb (groupDenominator (F := F) K p T c B)
    (by positivity) idx raw b aa (((T : ℝ) + 1)^c) (((T : ℝ) + 1)^c)
    (by positivity) (by positivity) hcinf hu hl block
    (fun g => wave_full_f (arr g)) hreg (fun g => wave_full_a (arr g)) reg'
    degree hdeg A Hbudget hA hcst hb' haa hbudget original x M hsmall hH hsize hR

end Q484.Local


