import Q484.HeightGrid.SeriesCut
import Q484.Height.MarkPrecision
import Q484.Local.Monomial

namespace Q484.HeightGrid
open Q484.Crystal
open Q484.Division
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral


noncomputable def seriesCutOrder (gain P : ℝ) : ℕ := ⌈(41 / gain) * P⌉₊

theorem seriesCutBudget {gain P m r : ℝ} (hg : 0 < gain) (hp : 0 ≤ P)
    (hm : m ≤ P) (hr : 0 ≤ r) (h : r ≤ (2 : ℝ)^(-gain)) :
    (2 : ℝ)^m * r^(seriesCutOrder gain P + 1) ≤ (2 : ℝ)^(-40 * P) := by
  have scale : 41 ≤ gain * (41 / gain) := by
    rw [mul_comm, div_mul_cancel₀ _ hg.ne']
  simpa only [div_one, seriesCutOrder] using
    (taylorPrecision (δ := 1) hr one_pos (le_refl ((2 : ℝ)^m))
      (by simpa only [div_one] using h : r / 1 ≤ (2 : ℝ)^(-gain))
      (taylorOrderBudget hp hg hm scale))

theorem gainRatio_lt_one {gain : ℝ} (hg : 0 < gain) : (2 : ℝ)^(-gain) < 1 := by
  simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (neg_lt_zero.mpr hg)

theorem MarkSeries.uniform_error {I J F K T : Type} [Field F] [NormedField K]
    [CompleteSpace K] (S : MarkSeries I J F T) (c : I → F)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (σ : F →+* K) (x : MarkParam I J → K)
    {gain m P : ℝ} (hg : 0 < gain) (hp : 0 ≤ P) (hm : m ≤ P)
    (R : MarkParam I J → ℝ) (pos : ∀ j, 0 ≤ R j)
    (hx : ∀ j, ‖x (.inl j)‖ ≤ R (.inl j) * (2 : ℝ)^(-gain))
    (hc : ∀ i, ‖σ (c i)‖ ≤ R (.inr i) * (2 : ℝ)^(-gain))
    (hj : ∀ n, ∀ b ∈ S.terms n, ‖eval x (MvPolynomial.map σ (S.jet n b))‖ *
      ∏ j, R (S.index n b j) ≤ (2 : ℝ)^m) :
    ‖(∑' n, eval x (MvPolynomial.map σ (S.layer c n))) -
      eval x (MvPolynomial.map σ (jetCut (S.layer c) (seriesCutOrder gain P)))‖ ≤
      (2 : ℝ)^(-40 * P) := by
  exact (S.trunc_error c (seriesCutOrder gain P) ultra σ x ((2 : ℝ)^m)
    ((2 : ℝ)^(-gain)) (by positivity) (by positivity) (gainRatio_lt_one hg)
    R pos hx hc hj).1.trans (seriesCutBudget hg hp hm (by positivity) le_rfl)

set_option linter.unusedVariables false in
set_option maxHeartbeats 8500000 in
theorem marked_budget_grid {F I Drow I₁ J₁ : Type} [AddCommGroup I] [Nonempty I] [Fintype Drow] [DecidableEq Drow] [Nonempty Drow] {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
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
    (gain : ℝ) (hg : 0 < gain)
    (hcut : ∀ t z i j w, jets t z i j w = jetCut (layers t z i j w) (seriesCutOrder gain prec))
    (hraw : ∀ t z i j, raw t z i j = contract row col k₀ test anchor (jets t z i j))
    (selected : Finset I) (hsel : selected.Nonempty) (n rawBits rows : ℕ) (hlen : n ^ 2 ≤ selected.card)
    (fw : complexBallApproximation F)
    (Hrow : ℝ) (hh : 0 ≤ Hrow) (hb : ballThreshold F + selected.card * Hrow ≤ rawBits * Real.log 2)
    (finBound : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain m₀ s₀ y, ∃ k r d,
      (raw u.1.1 u.1.2 (i,k) (i,r)).coeff d = z) Hrow)
    (off : ∀ q z (i j : I × Drow), i.1 ≠ j.1 → ∀ w h, h ≤ (seriesCutOrder gain prec) → layers q z i j w h = 0)
    (good : FinitePlace F → I → Prop) (good' : InfinitePlace F → I → Prop)
    (hc : ∀ l x, (selected.filter fun y => ¬ good l (x+y)).card ≤ rows)
    (hc' : ∀ l x, (selected.filter fun y => ¬ good' l (x+y)).card ≤ rows)
    (reg : ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) d i, good l i → ∀ k r,
      l ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ finBound l)
    (reg' : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) d i, good' l i → ∀ k r,
      ‖l.embedding ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l)
    (jetDegree : ℕ) (hdg : (seriesCutOrder gain prec) + jetDegree + fixedDegree row col k₀ test anchor ≤ d)
    {T : Type} (c : I₁ → F)
    (a : waveDomain m₀ s₀ y → (I × Drow) → (I × Drow) → Word I₁ J₁ k₀ → MarkSeries I₁ J₁ F T)
    (expand : ∀ (u : waveDomain m₀ s₀ y) i j w, layers u.1.1 u.1.2 i j w = (a u i j w).layer c)
    (degree : ∀ u i j w h, h ≤ (seriesCutOrder gain prec) → ∀ b ∈ (a u i j w).terms h,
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
    (hcost : m ≤ prec)
    (R : ↥(primesOverFinset place (𝓞 F)) → MarkParam I₁ J₁ → ℝ)
    (hposR : ∀ v j, 0 ≤ R v j)
    (hs : ∀ v j, ‖x v (.inl j)‖ ≤ R v (.inl j) * (2 : ℝ)^(-gain))
    (hs' : ∀ v i, ‖algebraMap F (receiveField F p place v) (c i)‖ ≤ R v (.inr i) * (2 : ℝ)^(-gain))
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
  exact marked_series_grid (L := L) row col k₀ test anchor p place σ₀ imag himag bits
    e f A₀ D hda had ha hd' y E Z hE he₀ hM hsmall hsize hrank hrd hbits₀ hd hn hu₀ hm₀
    hp hx hx' J hJ hden₀ hB hall t d localHeight prec hprec permutation raw jets layers
    (seriesCutOrder gain prec) hcut hraw selected hsel n rawBits rows hlen fw Hrow hh hb
    finBound aa hrow off good good' hc hc' reg reg' jetDegree hdg c a expand degree
    boundExp Hbudget hA hcst hb' haa hbudget original x m hm hR hz0 point hzero emb hemb
    horig ((2 : ℝ)^(-gain)) (by positivity) (gainRatio_lt_one hg)
    (seriesCutBudget hg hprec hcost (by positivity) le_rfl) R hposR hs hs' bound

end Q484.HeightGrid
