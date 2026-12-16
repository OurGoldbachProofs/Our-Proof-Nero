import Q484.HeightGrid.ArithmeticMarked
import Q484.HeightGrid.JetMarkedLayer

namespace Q484.HeightGrid
open Q484.Crystal
open Q484.Division
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

structure MarkSeries (I J F T : Type) [Field F] where
  terms : ℕ → Finset T
  jet : ℕ → T → MvPolynomial (MarkParam I J) F
  index : ∀ h, T → Fin h → MarkIndex I J ⊕ I

noncomputable def MarkSeries.layer {I J F T : Type} [Field F] (a : MarkSeries I J F T)
    (c : I → F) (h : ℕ) :=
  markedLayer h (a.terms h) (a.jet h) (fun t j => smallCoordinate c (a.index h t j))

set_option linter.unusedVariables false in
set_option maxHeartbeats 8500000 in
theorem marked_series_grid {F I Drow I₁ J₁ : Type} [AddCommGroup I] [Nonempty I] [Fintype Drow] [DecidableEq Drow] [Nonempty Drow] {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁] [Fintype J₁] [DecidableEq J₁]
    [Fintype (Col I₁ J₁)] [DecidableEq (Col I₁ J₁)]
    (row col : J₁ → I₁) (k₀ : ℕ) (test : MvPolynomial (MarkIndex I₁ J₁) ℚ)
    (anchor : MarkIndex I₁ J₁ → ℤ)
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
    (y : ℝ) (E : Fin (m₀*s₀) × Bool → ℤ → Matrix (I × Drow) (I × Drow) ℂ)
    (Z : Fin (m₀*s₀) × Bool → ℤ → Matrix (I × Drow) (I × Drow) F)
    {δ B₀ ρ : ℝ} {U M P₀ r T₀ : ℕ}
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ((distinguishedLift e (piMatrix (waveTerm f A₀ D t u)) - E t u).rank : ℝ) ≤ ρ)
    (he₀ : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ₀ (Z t u i j)‖ ≤ δ)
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
    (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥)
    (hden₀ : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, IdealClears J (Z t u i j))
    (hB : 0 ≤ B₀) (hall : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ (τ : F →+* ℂ) i j, ‖τ (Z t u i j)‖ ≤ B₀)
    (t d : ℕ)
    (localHeight prec : ℝ) (hprec : 0 ≤ prec)
    (permutation : Ideal (𝓞 F) → Equiv.Perm (I × Drow))
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix (I × Drow) (I × Drow) (MvPolynomial (MarkParam I₁ J₁) F))
    (jets : Fin (m₀*s₀) × Bool → ℤ → (I × Drow) → (I × Drow) →
      Word I₁ J₁ k₀ → MvPolynomial (MarkParam I₁ J₁) F)
    (layers : Fin (m₀*s₀) × Bool → ℤ → (I × Drow) → (I × Drow) →
      Word I₁ J₁ k₀ → ℕ → MvPolynomial (MarkParam I₁ J₁) F)
    (cut : ℕ) (hcut : ∀ t z i j w, jets t z i j w = jetCut (layers t z i j w) cut)
    (hraw : ∀ t z i j, raw t z i j = contract row col k₀ test anchor (jets t z i j))
    (selected : Finset I) (hsel : selected.Nonempty) (n rawBits rows : ℕ) (hlen : n ^ 2 ≤ selected.card)
    (fw : complexBallApproximation F)
    (Hrow : ℝ) (hh : 0 ≤ Hrow) (hb : ballThreshold F + selected.card * Hrow ≤ rawBits * Real.log 2)
    (finBound : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain m₀ s₀ y, ∃ k r d,
      (raw u.1.1 u.1.2 (i,k) (i,r)).coeff d = z) Hrow)
    (off : ∀ q z (i j : I × Drow), i.1 ≠ j.1 → ∀ w h, h ≤ cut → layers q z i j w h = 0)
    (good : FinitePlace F → I → Prop) (good' : InfinitePlace F → I → Prop)
    (hc : ∀ l x, (selected.filter fun y => ¬ good l (x+y)).card ≤ rows)
    (hc' : ∀ l x, (selected.filter fun y => ¬ good' l (x+y)).card ≤ rows)
    (reg : ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) d i, good l i → ∀ k r,
      l ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ finBound l)
    (reg' : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) d i, good' l i → ∀ k r,
      ‖l.embedding ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l)
    (jetDegree : ℕ) (hdg : cut + jetDegree + fixedDegree row col k₀ test anchor ≤ d)
    {T : Type} (c : I₁ → F)
    (a : waveDomain m₀ s₀ y → (I × Drow) → (I × Drow) → Word I₁ J₁ k₀ → MarkSeries I₁ J₁ F T)
    (expand : ∀ (u : waveDomain m₀ s₀ y) i j w, layers u.1.1 u.1.2 i j w = (a u i j w).layer c)
    (degree : ∀ u i j w h, h ≤ cut → ∀ b ∈ (a u i j w).terms h,
      ((a u i j w).jet h b).totalDegree ≤ jetDegree)
    (boundExp Hbudget : ℝ) (hA : 0 ≤ boundExp)
    (hcst : 1 + rows * (((selected.card : ℝ) + 1)^rows * (((selected.card : ℝ) + 1)^rows + 1)) ≤ (2 : ℝ) ^ boundExp)
    (hb' : ∀ w, 0 ≤ finBound w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ r, coefficientCost r finBound aa ≤ Hbudget)
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix (I × Drow) (I × Drow) (receiveField F p place v)) (x : ∀ v, (MarkParam I₁ J₁) → receiveField F p place v)
    (m : ℝ) (hm : 0 ≤ m)
    (hR : (2 : ℝ)^m * max 1 ((selected.card.factorial : ℝ)^rows * (2 : ℝ)^rawBits) ≤ (2 : ℝ)^localHeight)
    (hz0 : ∀ v (u : waveDomain m₀ s₀ y) i j, ‖(algebraMap F (receiveField F p place v)) (Z u.1.1 u.1.2 i j)‖ ≤ ((2 : ℝ)^m))
    {E₀ : Type} [Field E₀] [CharZero E₀]
    (point : MarkParam I₁ J₁ → E₀) (hzero : aeval (projectMarks point) test = 0)
    (emb : ∀ v, E₀ →ₐ[ℚ] receiveField F p place v) (hemb : ∀ v, x v = emb v ∘ point)
    (horig : ∀ v u i j, original v u i j = ∑ w,
      (∑' h, eval (x v) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        (layers u.1.1 u.1.2 (permutation v.val i) (permutation v.val j) w h))) *
      pureCoordinates (2*k₀) (direction I₁ J₁ (receiveField F p place v)) w)
    (ratio : ℝ) (hpos : 0 ≤ ratio) (hunit : ratio < 1)
    (hprecise : (2 : ℝ)^m * ratio ^ (cut+1) ≤ (2 : ℝ) ^ (-40 * prec))
    (R : ↥(primesOverFinset place (𝓞 F)) → MarkParam I₁ J₁ → ℝ)
    (hposR : ∀ v j, 0 ≤ R v j)
    (hs : ∀ v j, ‖x v (.inl j)‖ ≤ R v (.inl j) * ratio)
    (hs' : ∀ v i, ‖algebraMap F (receiveField F p place v) (c i)‖ ≤ R v (.inr i) * ratio)
    (bound : ∀ v u i j w h, ∀ b ∈ (a u i j w).terms h,
      ‖eval (x v) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        ((a u i j w).jet h b))‖ * ∏ l, R v ((a u i j w).index h b l) ≤ (2 : ℝ)^m) :
    let shift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix (I × Drow) (I × Drow) (MvPolynomial (MarkParam I₁ J₁) F) := fun v i z => waveShear (permutation v) (raw i z)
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
        bits U M r T₀ t d B₀ y m prec height J Z shift corr lift := by
  let layerValue := fun (v : ↥(primesOverFinset place (𝓞 F))) (u : waveDomain m₀ s₀ y) i j w (h : ℕ) =>
    eval (x v) (MvPolynomial.map (algebraMap F (receiveField F p place v))
      (layers u.1.1 u.1.2 (permutation v.val i) (permutation v.val j) w h))
  have coef (v : ↥(primesOverFinset place (𝓞 F))) (u : waveDomain m₀ s₀ y) i j w h :
      ‖layerValue v u i j w h‖ ≤ (2 : ℝ)^m * ratio^h := by
    dsimp only [layerValue]
    rw [expand u]
    let A := a u (permutation v.val i) (permutation v.val j) w
    exact markedCoordinate_gauss (receive_ultra F p place v) h (A.terms h) (A.jet h)
      c (A.index h) (algebraMap F (receiveField F p place v)) (x v) ((2 : ℝ)^m) ratio (by positivity)
      hpos (R v) (hposR v) (hs v) (hs' v)
      (bound v u (permutation v.val i) (permutation v.val j) w h)
  refine marked_arithmetic_grid (L := L) row col k₀ test anchor p place σ₀ imag himag bits
    e f A₀ D hda had ha hd' y E Z hE he₀ hM hsmall hsize hrank hrd hbits₀ hd hn hu₀ hm₀
    hp hx hx' J hJ hden₀ hB hall t d localHeight prec hprec permutation raw jets layers
    cut hcut hraw selected hsel n rawBits rows hlen fw Hrow hh hb finBound aa hrow off
    good good' hc hc' reg reg' jetDegree hdg ?_ boundExp Hbudget hA hcst hb' haa hbudget
    original x m hm hR hz0 point hzero emb hemb
    (fun v u i j w => ∑' h, layerValue v u i j w h) horig ratio
    hpos hunit.le hprecise coef ?_
  · intro u i j w h hh₀
    rw [expand u]
    exact markedCoordinate_degree h jetDegree ((a u i j w).terms h) ((a u i j w).jet h)
      c ((a u i j w).index h) (degree u i j w h hh₀)
  · intro v u i j w
    have conv : Summable (layerValue v u i j w) :=
      ((summable_geometric_of_lt_one hpos hunit).mul_left ((2 : ℝ)^m)).of_norm_bounded
        (coef v u i j w)
    exact conv.hasSum

end Q484.HeightGrid

