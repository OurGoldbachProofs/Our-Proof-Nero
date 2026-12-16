import Q484.Tensor.UniformShift
import Q484.Smooth.WaveTransfer

namespace Q484.Tensor
open Q484.Local Q484.Smooth MvPolynomial NumberField IsDedekindDomain
open scoped NumberField

abbrev waveDomain (m₀ s₀ : ℕ) (y : ℝ) :=
  {a : (Fin (m₀*s₀) × Bool) × ℤ // |a.2| ≤ (2 : ℤ)^(waveBit a.1) * ⌊y^3/2⌋₊}

instance waveDomainFinite (m₀ s₀ : ℕ) (y : ℝ) : Finite (waveDomain m₀ s₀ y) := by
  let r := fun t : Fin (m₀*s₀) × Bool => (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊
  let f : waveDomain m₀ s₀ y → (t : Fin (m₀*s₀) × Bool) × ↥(Finset.Icc (-(r t)) (r t)) :=
    fun a => ⟨a.1.1, ⟨a.1.2, Finset.mem_Icc.mpr (abs_le.mp a.2)⟩⟩
  apply Finite.of_injective f
  intro a b h
  apply Subtype.ext
  exact congrArg (fun q : (t : Fin (m₀*s₀) × Bool) × ↥(Finset.Icc (-(r t)) (r t)) =>
    (q.1, q.2.val)) h

set_option maxHeartbeats 2200000 in
theorem uniformWave {F I V : Type} {m₀ s₀ : ℕ} (y : ℝ) [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (s : Finset (Ideal (𝓞 F))) (K : ↥s → Type) [∀ v, NormedField (K v)]
    [∀ v, Algebra F (K v)]
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (K v)] (H P disc : ℝ)
    (w : ↥s → ℝ) (hw : ∀ v, w v ≤ 1)
    (prime : ↥s → HeightOneSpectrum (𝓞 F))
    (compatible : ∀ v (a : F), ‖algebraMap F (K v) a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (Ashift : (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I F)
    (shift : Ideal (𝓞 F) → (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I (MvPolynomial V F))
    (correction : Ideal (𝓞 F) → (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I F)
    (degree : ℕ) (hdeg : ∀ (v : ↥s) (u : waveDomain m₀ s₀ y) i j, (shift v.val u.1.1 u.1.2 i j).totalDegree ≤ degree)
    (B t c : ℕ) (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (X Y A Hbudget : ℝ) (hx : 0 ≤ X) (ha : 0 ≤ A)
    (hcst : 1 + c * (X * (Y + 1)) ≤ (2 : ℝ) ^ A)
    (hb : ∀ w, 0 ≤ b w) (ha' : ∀ w, 0 ≤ a w)
    (hbudget : ∀ r, coefficientCost r b a ≤ Hbudget)
    (hfin : ∀ (l : FinitePlace F) (v : ↥s) (u : waveDomain m₀ s₀ y) i j (d : V →₀ ℕ),
      l ((((shift v.val u.1.1 u.1.2).map (fun q => q.coeff d)) * correction v.val u.1.1 u.1.2 : Matrix I I F) i j) ≤
        max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b l * (l ((t.factorial : F) ^ c))⁻¹))
    (hinf : ∀ (l : InfinitePlace F) (v : ↥s) (u : waveDomain m₀ s₀ y) i j (d : V →₀ ℕ),
      ‖l.embedding ((((shift v.val u.1.1 u.1.2).map (fun q => q.coeff d)) * correction v.val u.1.1 u.1.2 : Matrix I I F) i j)‖ ≤
        (2 : ℝ) ^ a l + c * (X * ((2 : ℝ) ^ a l * Y + 1)))
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix I I (K v)) (x : ∀ v, V → K v)
    (M : ℝ) (hs : (2 : ℝ) ^ (-40 * P) ≤ ((2 : ℝ)^M)) (hH : 0 ≤ H) (hsize : ((2 : ℝ)^M) ≤ (2 : ℝ) ^ H) :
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
    (∀ v (u : waveDomain m₀ s₀ y) i j, ‖((sample v u).map (eval (x v)) * corr v u) i j‖ ≤ (2 : ℝ) ^ H) →
    (∀ (v : ↥s) (z : K v), ‖z‖ ≤ 1 → ∀ R : ℝ,
      disc ≤ R + w v * (-Real.log ((p : ℝ) ^ m)) →
      ∃ a : F, (∀ l : HeightOneSpectrum (𝓞 F), l ≠ prime v → l.valuation F a ≤ 1) ∧
        ‖σ v a - z‖ ≤ ‖(p : K v) ^ m‖ ∧ ∀ τ : F →+* ℂ, ‖τ a‖ ≤ Real.exp R) →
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
        ((E v u).rank : ℝ) * (Real.exp disc * (p : ℝ) ^ m / (p : ℝ) ^ e) ^ 2) ∧
      (∀ (v : ↥s) (u : waveDomain m₀ s₀ y), ((lift v.val u).map (σ v)).rank ≤ (E v u).rank) ∧
      (∀ (v : ↥s) (u : waveDomain m₀ s₀ y) i j, localPair ((2 : ℝ)^M) ((2 : ℝ) ^ (-40 * P)) (σ v (Ashift u.1.1 u.1.2 i j))
        (eval (x v) ((sample v u * (corr v u).map C +
          ((lift v.val u).map (σ v)).map C : Matrix I I (MvPolynomial V (K v))) i j))) ∧
      jointEnvelope (K := F) (fun z => ∃ v : ↥s, ∃ u : waveDomain m₀ s₀ y, ∃ i j d,
        ((shift v.val u.1.1 u.1.2 * (correction v.val u.1.1 u.1.2).map C + (lift v.val u).map C :
          Matrix I I (MvPolynomial V F)) i j).coeff d = z)
        ((B + Hbudget + Real.log ((t.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 + (2 * (e : ℝ) * Real.log p + Real.log (max 1
          ((Fintype.card I : ℝ) * (Real.exp disc * (p : ℝ) ^ m / (p : ℝ) ^ e) ^ 2))) +
          Real.log 2) ∧
      (∀ (v : ↥s) (u : waveDomain m₀ s₀ y) i j, (MvPolynomial.map (σ v) (shift v.val u.1.1 u.1.2 i j)).totalDegree ≤ degree) ∧
      ∀ (v : ↥s) (u : waveDomain m₀ s₀ y), ((shift v.val u.1.1 u.1.2 * (correction v.val u.1.1 u.1.2).map C +
        (lift v.val u).map C).map (MvPolynomial.map (σ v))) =
          sample v u * (corr v u).map C + ((lift v.val u).map (σ v)).map C := by
  intro σ sample corr E L e m hl ht hc fw
  obtain ⟨f,D,hD,hn,hlog,clear,arch,rank,pair,height,deg,base⟩ :=
    uniformShift s K ultra p H P disc w hw prime compatible
      (fun u : waveDomain m₀ s₀ y => Ashift u.1.1 u.1.2)
      (fun v (u : waveDomain m₀ s₀ y) => shift v u.1.1 u.1.2)
      (fun v (u : waveDomain m₀ s₀ y) => correction v u.1.1 u.1.2)
      degree hdeg B t c b a X Y A Hbudget hx ha hcst hb ha' hbudget hfin hinf
      original x ((2 : ℝ)^M) hs hH hsize hl ht hc fw
  let lift := fun v (t : Fin (m₀*s₀) × Bool) (z : ℤ) =>
    if h : |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ then f v ⟨(t,z),h⟩ else 0
  refine ⟨lift,?_,?_,?_,?_⟩
  · intro v t z h i j
    simp only [lift, dif_pos h]
    exact pair v ⟨(t,z),h⟩ i j
  · intro v t z h i j
    exact deg v ⟨(t,z),h⟩ i j
  · intro v t z h
    simp only [lift, dif_neg h]
  · have heq : (fun v (u : waveDomain m₀ s₀ y) => lift v u.1.1 u.1.2) = f := by
      funext v u
      simp only [lift, dif_pos u.property]
    rw [heq]
    exact ⟨D,hD,hn,hlog,clear,arch,rank,pair,height,deg,base⟩

end Q484.Tensor

