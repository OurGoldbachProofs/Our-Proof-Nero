import Q484.Criterion.NaturalShift
import Q484.Criterion.WordLocal
import Q484.Criterion.ArithmeticGrid
import Q484.Criterion.ReceivingActual
import Q484.Criterion.ReceivingGoal
import Q484.Division.ReceiveFW

namespace Q484.Criterion
open Q484.Division
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option linter.unusedVariables false in
set_option maxHeartbeats 8500000 in
theorem alphabetGrid {F I V Drow : Type} [AddCommGroup I] [Nonempty I] [Fintype Drow] [DecidableEq Drow] [Nonempty Drow] {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    [NeZero N] {Y Y₀ : Fin m₀ → Type}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    [∀ j, Fintype (Y₀ j)] [∀ j, DecidableEq (Y₀ j)]
    [Nonempty (sliceData H m₀ N s₀)]
    (σ₀ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1) (bits : ℕ)
    (e : (I × Drow) ≃ Fin H × (∀ j, Y j)) (f : ∀ j, Fin N ↪ Y₀ j)
    (A₀ : ∀ j, Matrix (Y j) (Y₀ j) ℂ) (D : ∀ j, Matrix (Y₀ j) (Y j) ℂ)
    {b : Fin m₀ → ℝ}
    (hda : ∀ j, D j * A₀ j = 1) (had : ∀ j, A₀ j * D j = 1)
    (ha : ∀ j i k, ‖A₀ j i k‖ ≤ b j) (hd' : ∀ j i k, ‖D j i k‖ ≤ b j)
    (y : ℝ) {δ B₀ ρ : ℝ} {U M P₀ r T₀ : ℕ}
    {S : Type} (letter : S → Matrix (I × Drow) (I × Drow) F)
    (principal change error : S → Matrix (I × Drow) (I × Drow) ℂ)
    (word : Fin (m₀*s₀) × Bool → ℤ → List S)
    (B ε C₀ : ℝ) (hB₁ : 1 ≤ B) (hε : 0 ≤ ε)
    (hsplit : ∀ a, (letter a).map σ₀ = principal a + change a + error a)
    (hprincipal : ∀ a i j, ‖principal a i j‖ ≤ B)
    (hperturb : ∀ a i j, ‖principal a i j + error a i j‖ ≤ B)
    (herr : ∀ a i j, ‖error a i j‖ ≤ ε)
    (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥) (hden : ∀ a i j, IdealClears J (letter a i j))
    (hC₀ : 0 ≤ C₀) (hemb : ∀ (τ : F →+* ℂ) a i j, ‖τ (letter a i j)‖ ≤ C₀)
    (len : ℕ) (hcard : ((Fintype.card (I × Drow) : ℝ) * C₀ + 1)^len ≤ B₀)
    (model : ∀ (t : Fin (m₀*s₀) × Bool) (u : ℤ), |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      (word t u).length ≤ len ∧
      (Fintype.card (I × Drow) : ℝ)^(word t u).length * ((word t u).length + 1 : ℕ) *
        B^(word t u).length * ε ≤ δ ∧
      ∃ A : ∀ j, Matrix (Y j) (Y j) ℂ,
        (∀ j, j ≠ gridActive t → A j = 1) ∧
        (∀ j, j = gridActive t → ∀ i k : Fin N, (k.val : ℤ) = (i.val : ℤ) - u →
          ∀ z, (A j * (A₀ j).submatrix id (f j)) z i = A₀ j z (f j k)) ∧
        ((H * (∑ j, ((if j = gridActive t then u.natAbs else 0) + (Fintype.card (Y j) - N)) *
          ∏ k ∈ Finset.univ.erase j, Fintype.card (Y k)) +
          (distinguishedLift e (piMatrix A) - ((word t u).map principal).prod).rank +
          ((word t u).map fun a => (change a).rank).sum : ℕ) : ℝ) ≤ ρ)
    (hM : (∏ j, ((N : ℝ) * b j)) ≤ 2^M)
    (hsmall : ((waveIndices y).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B₀) ≤ 1 / 2^(P₀+1))
    (hsize : ((waveIndices y).card : ℝ) * (δ + B₀) ≤ 2^T₀)
    (hrank : ∀ t : Fin (m₀*s₀) × Bool,
      H * ((8 * (1/y) * N + 4 * (2 : ℝ)^(waveBit t)) *
          ∏ k ∈ Finset.univ.erase (gridActive t), (Fintype.card (Y k) : ℝ)) +
          (waveIndices y).card * ρ ≤ r)
    (hrd : r ≤ 2^U) (hbits₀ : P₀+U+(2*U+2*M+T₀+1)+4 ≤ bits)
    (hd : Fintype.card (I × Drow) ≤ 2^(U/2)) (hn : m₀*s₀+1 ≤ U)
    (hu₀ : 1024 ≤ U) (hm₀ : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P₀)
    (hx : 0 ≤ y) (hx' : (U:ℝ)^1203 ≤ y^3)
    (t d : ℕ)
    (localHeight prec : ℝ) (hprec : 0 ≤ prec)
    (permutation : Ideal (𝓞 F) → Equiv.Perm (I × Drow))
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix (I × Drow) (I × Drow) (MvPolynomial V F))
    (selected : Finset I) (hsel : selected.Nonempty) (n rawBits rows : ℕ) (hlen : n ^ 2 ≤ selected.card)
    (fw : complexBallApproximation F)
    (Hrow : ℝ) (hh : 0 ≤ Hrow) (hb : ballThreshold F + selected.card * Hrow ≤ rawBits * Real.log 2)
    (finBound : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain m₀ s₀ y, ∃ k r d,
      (raw u.1.1 u.1.2 (i,k) (i,r)).coeff d = z) Hrow)
    (block : ∀ q z (i j : I × Drow), i.1 ≠ j.1 → raw q z i j = 0)
    (good : FinitePlace F → I → Prop) (good' : InfinitePlace F → I → Prop)
    (hc : ∀ l x, (selected.filter fun y => ¬ good l (x+y)).card ≤ rows)
    (hc' : ∀ l x, (selected.filter fun y => ¬ good' l (x+y)).card ≤ rows)
    (reg : ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) d i, good l i → ∀ k r,
      l ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ finBound l)
    (reg' : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) d i, good' l i → ∀ k r,
      ‖l.embedding ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l)
 (hdeg : ∀ (u : waveDomain m₀ s₀ y) i j, (raw u.1.1 u.1.2 i j).totalDegree ≤ d)
    (boundExp Hbudget : ℝ) (hA : 0 ≤ boundExp)
    (hcst : 1 + rows * (((selected.card : ℝ) + 1)^rows * (((selected.card : ℝ) + 1)^rows + 1)) ≤ (2 : ℝ) ^ boundExp)
    (hb' : ∀ w, 0 ≤ finBound w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ r, coefficientCost r finBound aa ≤ Hbudget)
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix (I × Drow) (I × Drow) (receiveField F p place v)) (x : ∀ v, V → receiveField F p place v)
    (m : ℝ) (hm : 0 ≤ m)
    (hR : (2 : ℝ)^m * max 1 ((selected.card.factorial : ℝ)^rows * (2 : ℝ)^rawBits) ≤ (2 : ℝ)^localHeight)
    (m₁ : ℝ) (hm₁ : 0 ≤ m₁) (hcost : len * m₁ ≤ m)
    (hletter : ∀ v a i j, ‖algebraMap F (receiveField F p place v) (letter a i j)‖ ≤ (2 : ℝ)^m₁)
    (ht0 : ∀ v (u : waveDomain m₀ s₀ y) i j, ‖(original v u - ((waveShear (permutation v.val) (raw u.1.1 u.1.2)).map (MvPolynomial.map (algebraMap F (receiveField F p place v)))).map (eval (x v))) i j‖ ≤ (2 : ℝ) ^ (-40 * prec))
    (ho0 : ∀ v (u : waveDomain m₀ s₀ y) i j, ‖original v u i j‖ ≤ (2 : ℝ)^m)
    :
    let Z := fun t u => ((word t u).map letter).prod
    let shift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix (I × Drow) (I × Drow) (MvPolynomial V F) := fun v i z => waveShear (permutation v) (raw i z)
    let logPrime := Real.log p / Real.log 2
    let valBound : ℕ := ⌈localHeight / logPrime⌉₊
    let modOrder : ℕ := 2 * valBound + ⌈40 * prec / logPrime⌉₊ + 1
    let height : ℝ := ((rawBits + Hbudget + Real.log ((selected.card.factorial : ℝ) ^ rows) / Real.log 2 + boundExp) * Real.log 2 + (2 * (valBound : ℝ) * Real.log p + Real.log (max 1
          ((Fintype.card (I × Drow) : ℝ) * (Real.exp (ballThreshold F) * (p : ℝ) ^ modOrder / (p : ℝ) ^ valBound) ^ 2))) +
          Real.log 2)
    ∃ correction : Matrix (I × Drow) (I × Drow) F, (1 - correction).rank * n ≤ 2 * rows * Fintype.card (I × Drow) ∧
    let corr : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix (I × Drow) (I × Drow) F :=
      fun v _ _ => waveShear (permutation v) correction
    let residual := fun (v : ↥(primesOverFinset place (𝓞 F))) (u : waveDomain m₀ s₀ y) =>
      (Z u.1.1 u.1.2).map (algebraMap F (receiveField F p place v)) - original v u +
      ((shift v.val u.1.1 u.1.2).map (MvPolynomial.map (algebraMap F (receiveField F p place v)))).map (eval (x v)) *
        (1 - (corr v.val u.1.1 u.1.2).map (algebraMap F (receiveField F p place v)))
    ∃ lift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix (I × Drow) (I × Drow) F,
      (∀ (v : ↥(primesOverFinset place (𝓞 F))) (u : waveDomain m₀ s₀ y),
        ((lift v.val u.1.1 u.1.2).map (algebraMap F (receiveField F p place v))).rank ≤ (residual v u).rank) ∧
      (∀ (v : ↥(primesOverFinset place (𝓞 F))) (u : waveDomain m₀ s₀ y) i j (τ : F →+* ℂ),
        ‖τ (lift v.val u.1.1 u.1.2 i j)‖ ≤ ((residual v u).rank : ℝ) *
        (Real.exp (ballThreshold F) * (p : ℝ) ^ modOrder / (p : ℝ) ^ valBound) ^ 2) ∧
      ReceivingObstruction (H := H) (N := N) (m₀ := m₀) (s₀ := s₀) (L := L)
        p place
        bits U M r T₀ t d B₀ y m prec height (J ^ len) Z shift corr lift := by
  intro Z
  have hz0 := wordLocalWave p place m₀ s₀ y letter word len m₁ m hm₁ hcost
    (fun u => (model u.1.1 u.1.2 u.2).1) hletter
  obtain ⟨E,hE,he₀,hJ',hden₀,hall⟩ := naturalShift e f A₀ D hda had σ₀ letter
    principal change error word B ε y ρ δ C₀ hB₁ hε hsplit hprincipal hperturb herr
    J hJ hden hC₀ hemb len model
  have hB : 0 ≤ B₀ := le_trans (by positivity) hcard
  exact arithmeticGrid (L := L) p place σ₀ imag himag bits e f A₀ D hda had ha hd' y E Z
    hE he₀ hM hsmall hsize hrank hrd hbits₀ hd hn hu₀ hm₀ hp hx hx' (J ^ len) hJ' hden₀ hB
    (fun a u hu τ i j => (hall a u hu τ i j).trans hcard)
    t d localHeight prec hprec permutation raw selected hsel n rawBits rows hlen fw
    Hrow hh hb finBound aa hrow block good good' hc hc' reg reg' hdeg boundExp Hbudget
    hA hcst hb' haa hbudget original x m hm hR hz0 ht0 ho0
end Q484.Criterion

