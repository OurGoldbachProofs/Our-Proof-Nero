import Q484.Local.GroupedCorrection
import Q484.Local.WholeWave
import Q484.Local.WholeDegree

namespace Q484.Local
open Q484.Tensor Q484.Smooth MvPolynomial NumberField IsDedekindDomain
open scoped NumberField

set_option maxHeartbeats 2200000 in
theorem groupedWave {F I V G D : Type} [DecidableEq G] [Fintype G] [DecidableEq D] [Fintype D] {m₀ s₀ : ℕ} (y : ℝ) [Field F] [NumberField F]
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
    (r : G → Finset (FinitePlace F))
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (Mf : G → FinitePlace F → ℝ) (Ma : G → InfinitePlace F → ℝ)
    (f : ∀ g, Fin (t g) → FinitePlace F → ℝ) (a : ∀ g, Fin (t g) → InfinitePlace F → ℝ)
    (Hrow R : ℝ) (hh : 0 ≤ Hrow)
    (hc : ∀ g l, (bad g l).card ≤ c)
    (hs : ∀ g l, l ∉ r g → bad g l = ∅)
    (htwo : ∀ g (l : FinitePlace F), l ∉ r g → l ((2 : F)^B) = 1)
    (hone : ∀ g l, l ∉ r g → Mf g l = 1)
    (hval : ∀ g (l : FinitePlace F), l ∈ r g → ∃ x : F, x ≠ 0 ∧ l x = Mf g l)
    (hm : ∀ g l, 1 ≤ Mf g l) (hm' : ∀ g l, 0 < Ma g l)
    (hf : ∀ g l, l ∈ r g → Real.log (Mf g l) ≤ ∑ i, f g i l)
    (ha : ∀ g l, Real.log (Ma g l) ≤ ∑ i, a g i l)
    (hrow : ∀ g i, coefficientCost (r g) (f g i) (a g i) ≤ Hrow)
    (hb : ballThreshold F + T * Hrow ≤ B * Real.log 2)
    (hd : ∀ w, ‖algebraMap F (K w) ((T.factorial : F)^c * (2 : F)^B)‖⁻¹ ≤ R)
    (hr : 0 ≤ R) (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V F))
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hcinf : ∀ g l, (bad' g l).card ≤ c)
    (hu : ∀ g i h, ‖rowVandermonde (rowNode (s := t g) ℂ) c i h‖ ≤ X)
    (hl : ∀ g l h j, ‖rowLagrange (rowNode ℂ) (bad' g l) c h j‖ ≤ Y)
    (block : ∀ g (u : waveDomain m₀ s₀ y) (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u.1.1 u.1.2 g i j = 0)
    (full : ∀ g (l : FinitePlace F) (u : waveDomain m₀ s₀ y) d i k r, l ((raw u.1.1 u.1.2 g (i,k) (i,r)).coeff d) ≤ Mf g l)
    (reg : ∀ g (l : FinitePlace F) (u : waveDomain m₀ s₀ y) d i, i ∉ bad g l → ∀ k r,
      l ((raw u.1.1 u.1.2 g (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l)
    (full' : ∀ g (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) d i k r,
      ‖l.embedding ((raw u.1.1 u.1.2 g (i,k) (i,r)).coeff d)‖ ≤ Ma g l)
    (reg' : ∀ g (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) d i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding ((raw u.1.1 u.1.2 g (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l) 
    (degree : ℕ) (hdeg : ∀ (u : waveDomain m₀ s₀ y) g i j, (raw u.1.1 u.1.2 g i j).totalDegree ≤ degree)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (X * (Y + 1)) ≤ (2 : ℝ) ^ A)
    (hb' : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ r, coefficientCost r b aa ≤ Hbudget)
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix I I (K v)) (x : ∀ v, V → K v)
    (M : ℝ) (hsmall : (2 : ℝ) ^ (-40 * P) ≤ ((2 : ℝ)^M)) (hH : 0 ≤ H) (hsize : ((2 : ℝ)^M) ≤ (2 : ℝ) ^ H)
    (hR : (2 : ℝ)^M * max 1 R ≤ (2 : ℝ)^H) :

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
  intro total shift σ sample htrue htaylor ho
  obtain ⟨U, hrank, hU, hfin, hinf⟩ := groupedCorrection fw K prime compatible ultra
    t T B c ht r bad bad' Mf Ma f a Hrow R hh hc hs htwo hone hval hm hm' hf ha hrow hb hd
    hr idx (fun u : waveDomain m₀ s₀ y => raw u.1.1 u.1.2) b aa X Y hx hy hcinf hu hl
    block full reg full' reg'
  refine ⟨U, hrank, ?_⟩
  intro correction corr E L e m
  have deg : ∀ (u : waveDomain m₀ s₀ y) i j, (total u.1.1 u.1.2 i j).totalDegree ≤ degree :=
    fun u => sumGrid_totalDegree idx (raw u.1.1 u.1.2) degree (hdeg u)
  obtain ⟨lift, rest⟩ := wholeWave y s K ultra p H P (ballThreshold F)
    (fun v => ballWeight p (prime v)) (fun v => ballWeight_le_one p (prime v)) prime
    compatible Ashift π total T c U degree deg B b aa X Y A Hbudget hx hA hcst hb' haa
    hbudget hfin hinf original x M hsmall hH hsize htrue htaylor ho R hr hR hU
    (ballPlaces K p m prime compatible dense ultra fw.finite)
  refine ⟨lift, ?_, rest⟩
  intro v u
  exact wholeDegree_map (σ v) (shift v.val u.1.1 u.1.2) (correction v.val u.1.1 u.1.2)
    (lift v.val u.1.1 u.1.2) (rest.2.1 v u.1.1 u.1.2 u.2)

end Q484.Local
