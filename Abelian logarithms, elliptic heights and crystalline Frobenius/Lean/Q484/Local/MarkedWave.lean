import Q484.Local.SharedWave
import Q484.Local.CorrectedFiniteMatrix
import Q484.Local.CorrectedArchMatrix
import Q484.Local.BallPlaces
namespace Q484.Local
open Q484.Tensor Q484.Smooth MvPolynomial NumberField IsDedekindDomain
open scoped NumberField

set_option maxHeartbeats 2200000 in
theorem markedWave {F I V D : Type} [Fintype D] [DecidableEq D] {m₀ s₀ : ℕ} (y : ℝ) [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (s : Finset (Ideal (𝓞 F))) (K : ↥s → Type) [∀ v, NormedField (K v)]
    [∀ v, Algebra F (K v)]
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (K v)] (H P : ℝ)
    (dense : ∀ v, DenseRange (algebraMap F (K v)))
    (prime : ↥s → HeightOneSpectrum (𝓞 F))
    (compatible : ∀ v (a : F), ‖algebraMap F (K v) a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (Ashift : (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I F)
    (π : Ideal (𝓞 F) → Equiv.Perm I)
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I (MvPolynomial V F))
    {t c : ℕ} (idx : I ≃ Fin t × D) (U : Matrix (Fin c) (Fin t) F)
    (degree : ℕ) (hdeg : ∀ (u : waveDomain m₀ s₀ y) i j, (raw u.1.1 u.1.2 i j).totalDegree ≤ degree)
    (B : ℕ) (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (X Y A Hbudget : ℝ) (hx : 0 ≤ X) (ha : 0 ≤ A)
    (hcst : 1 + c * (X * (Y + 1)) ≤ (2 : ℝ) ^ A)
    (hb : ∀ w, 0 ≤ b w) (ha' : ∀ w, 0 ≤ a w)
    (hbudget : ∀ r, coefficientCost r b a ≤ Hbudget)
    (bad : FinitePlace F → Finset (Fin t)) (bad' : InfinitePlace F → Finset (Fin t))
    (Mf : FinitePlace F → ℝ) (Ma : InfinitePlace F → ℝ)
    (hm : ∀ l, 0 < Mf l) (hm' : ∀ l, 0 < Ma l)
    (hc : ∀ l, (bad l).card ≤ c) (hc' : ∀ l, (bad' l).card ≤ c)
    (hy : 0 ≤ Y) (hu : ∀ i h, ‖rowVandermonde (rowNode (s := t) ℂ) c i h‖ ≤ X)
    (hlag : ∀ (l : InfinitePlace F) h j, ‖rowLagrange (rowNode ℂ) (bad' l) c h j‖ ≤ Y)
    (hv : ∀ (l : FinitePlace F) h j, l (rowLagrange (rowNode F) (bad l) c h j - U h j) ≤
      (l ((2 : F) ^ B))⁻¹ / Mf l)
    (hv' : ∀ (l : InfinitePlace F) h j, ‖rowLagrange (rowNode ℂ) (bad' l) c h j - l.embedding (U h j)‖ ≤ (Ma l)⁻¹)
    (block : ∀ (u : waveDomain m₀ s₀ y) (i j : Fin t × D), i.1 ≠ j.1 →
      raw u.1.1 u.1.2 (idx.symm i) (idx.symm j) = 0)
    (full : ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) d i k n,
      l ((raw u.1.1 u.1.2 (idx.symm (i,k)) (idx.symm (i,n))).coeff d) ≤ Mf l)
    (reg : ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) d i, i ∉ bad l → ∀ k n,
      l ((raw u.1.1 u.1.2 (idx.symm (i,k)) (idx.symm (i,n))).coeff d) ≤ (2 : ℝ) ^ b l)
    (full' : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) d i k n,
      ‖l.embedding ((raw u.1.1 u.1.2 (idx.symm (i,k)) (idx.symm (i,n))).coeff d)‖ ≤ Ma l)
    (reg' : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) d i, i ∉ bad' l → ∀ k n,
      ‖l.embedding ((raw u.1.1 u.1.2 (idx.symm (i,k)) (idx.symm (i,n))).coeff d)‖ ≤ (2 : ℝ) ^ a l)
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix I I (K v)) (x : ∀ v, V → K v)
    (M : ℝ) (hs : (2 : ℝ) ^ (-40 * P) ≤ ((2 : ℝ)^M)) (hH : 0 ≤ H) (hsize : ((2 : ℝ)^M) ≤ (2 : ℝ) ^ H) :
    let shift := fun v i z => waveShear (π v) (raw i z)
    let correction := fun v (_ : Fin (m₀*s₀) × Bool) (_ : ℤ) => waveShear (π v) (reindexedCorrection idx U)
    let σ := fun v => algebraMap F (K v)
    let sample := fun (v : ↥s) (u : waveDomain m₀ s₀ y) => (shift v.val u.1.1 u.1.2).map (MvPolynomial.map (σ v))
    let corr := fun (v : ↥s) (u : waveDomain m₀ s₀ y) => (correction v.val u.1.1 u.1.2).map (σ v)
    let E := fun (v : ↥s) (u : waveDomain m₀ s₀ y) => (Ashift u.1.1 u.1.2).map (σ v) - original v u +
      (sample v u).map (eval (x v)) * (1 - corr v u)
    let L := Real.log p / Real.log 2
    let e := ⌈H / L⌉₊
    let m := 2 * e + ⌈40 * P / L⌉₊ + 1
    (∀ v (u : waveDomain m₀ s₀ y) i j, ‖σ v (Ashift u.1.1 u.1.2 i j)‖ ≤ ((2 : ℝ)^M)) →
    (∀ v (u : waveDomain m₀ s₀ y) i j, ‖(original v u - (sample v u).map (eval (x v))) i j‖ ≤ (2 : ℝ) ^ (-40 * P)) →
    (∀ v (u : waveDomain m₀ s₀ y) i j, ‖original v u i j‖ ≤ (2 : ℝ)^M) →
    ∀ R : ℝ, 0 ≤ R → (2 : ℝ)^M * max 1 R ≤ (2 : ℝ)^H →
    (∀ v i j, ‖σ v (U i j)‖ ≤ R) →
    finiteBallApproximation F →
    ∃ lift : Ideal (𝓞 F) → (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I F,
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
        ((B + Hbudget + Real.log ((t.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 + (2 * (e : ℝ) * Real.log p + Real.log (max 1
          ((Fintype.card I : ℝ) * (Real.exp (ballThreshold F) * (p : ℝ) ^ m / (p : ℝ) ^ e) ^ 2))) +
          Real.log 2) ∧
      (∀ (v : ↥s) (u : waveDomain m₀ s₀ y) i j, (MvPolynomial.map (σ v) (shift v.val u.1.1 u.1.2 i j)).totalDegree ≤ degree) ∧
      ∀ (v : ↥s) (u : waveDomain m₀ s₀ y), ((shift v.val u.1.1 u.1.2 * (correction v.val u.1.1 u.1.2).map C +
        (lift v.val u).map C).map (MvPolynomial.map (σ v))) =
          sample v u * (corr v u).map C + ((lift v.val u).map (σ v)).map C := by
  intro shift correction σ sample corr E L e m hl ht ho R hr hR hU fw
  let f := fun (_ : Unit) (u : waveDomain m₀ s₀ y) => raw u.1.1 u.1.2
  have hblock : ∀ (_ : Unit) (u : waveDomain m₀ s₀ y) (d : V →₀ ℕ) (i j : Fin t × D),
      i.1 ≠ j.1 → ((raw u.1.1 u.1.2 (idx.symm i) (idx.symm j)).coeff d) = 0 := by
    intro _ u d i j h
    simp [block u i j h]
  have hfin := corrected_finite_matrix (fun _ : Unit => idx) U f bad b Mf B hm hc hv
    hblock (fun l _ => full l) (fun l _ => reg l)
  have hinf := corrected_arch_matrix (fun _ : Unit => idx) U f bad' a Ma X Y hx hy hm' hc'
    hu hlag hv' hblock (fun l _ => full' l) (fun l _ => reg' l)
  exact sharedWave y s K ultra p H P (ballThreshold F) (fun v => ballWeight p (prime v))
    (fun v => ballWeight_le_one p (prime v)) prime compatible Ashift π raw idx U degree hdeg
    B b a X Y A Hbudget hx ha hcst hb ha' hbudget (fun l => hfin l ()) (fun l => hinf l ())
    original x M hs hH hsize hl ht ho R hr hR hU (ballPlaces K p m prime compatible dense ultra fw)

end Q484.Local
