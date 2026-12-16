import Q484.General.AbsorbLift
import Q484.General.PolynomialWordRegister
import Q484.Criterion.WholeSampleBound
namespace Q484.General
open Q484.Local
open Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Matrix MvPolynomial
variable {F X Core A Rep W : Type} [Field F] [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
  {H m N s : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
theorem rank_word_register_model {Ξ : Type}
    {n rows r liftRank bits U₀ M T : ℕ} {k m₂ : ℕ}
    (letters : Ξ → Matrix X X (MvPolynomial W F))
    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (U r₁ : ℕ) (x bound B₁ b₁ α B : ℝ)
    (τ : F →+* ℂ) (a : W → F) (scale : F)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (π : Equiv.Perm X) (correction : Matrix X X F)
    (lift : Fin (m*s) × Bool → ℤ → Matrix X X F)
    (fiber : OrbitFiber (m₂ := m₂) (fun l => (letters l).map (eval a)) τ encode Core A Rep U r₁ x bound B₁ b₁ α)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hb₁ : b₁ + α ≤ B)
    (hk : 0 < k)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (height : WholeHeight bits U₀ M T r w c out input)
    (R δ opBound scaleBound : ℝ) (hd : 0 ≤ δ) (hB₁ : 0 ≤ B₁)
    (hlift : ∀ t j, j ∈ waveIndices x → ((lift t (u t j)).map τ).rank ≤ liftRank)
    (hscale : ‖τ scale‖ ≤ scaleBound)
    (hop : ∀ t j, j ∈ waveIndices x → ∀ i l, ‖τ (eval a
      ((waveShear π ((digitsOf t (u t j)).map letters).prod * (waveShear π correction).map C +
        (lift t (u t j)).map C : Matrix X X (MvPolynomial W F)) i l))‖ ≤ opBound)
    (hRop : ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * opBound) +
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U₀+2*M+T+1) + 2 / (2 : ℝ)^bits) + δ ≤ R)
    (hRo : scaleBound * (2^M + 2 / (2 : ℝ)^bits) ≤ R)
    (hRi : 2^M + 2 / (2 : ℝ)^bits ≤ R)
    (he : ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * (Fintype.card X * B)^(k * (3 * 2^k)) * α + 0)) ≤ δ)
    (coreBound cap entryBound budget : ℝ) (digits width : ℕ)
    (hb : 0 ≤ bound) (hR : 0 ≤ R) (hc : 0 ≤ coreBound)
    (hcore : ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      ((Fintype.card Core:ℝ) * B₁)^(k * (3 * 2^k))) ≤ coreBound)
    (hrank : ∀ t, ((c t).map τ).rank ≤ r)
    (hn : 0 < n) (hcorrection : (1 - correction).rank * n ≤ 2 * rows * Fintype.card X)
    (hcost : (r + (waveIndices x).card * liftRank) * n + 2 * rows * Fintype.card X ≤ r₁ * n)
    (hwidth : ⌊(Fintype.card A:ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ ≤ width)
    (hbudget : (Fintype.card X : ℝ)^2 * bound * R * bound + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (bound * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * bound) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits)
    (tolerance : ℝ) (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tolerance) :
    let poly := fun t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) • (waveShear π ((digitsOf t (u t j)).map letters).prod * (waveShear π correction).map C + (lift t (u t j)).map C)) + (c t).map C
    RegisterModel Core Rep H m N s (Fintype.card A) digits width entryBound budget tolerance
      ((scale • (sliceMatrix poly word (out.map C) (input.map C)).map (eval a)).map τ) := by
  have hlen (t j) (hj : j ∈ waveIndices x) : (digitsOf t (u t j)).length = k * (3 * 2^k) := by
    obtain ⟨d,heq⟩ := hrep t (u t j) (hu t j hj)
    rw [heq, List.length_map, digitLetters_length]
  obtain ⟨hw,hc₀,ho,hi⟩ := height
  let c' := fun t => c t + ∑ j ∈ waveIndices x, w t j • lift t (u t j)
  let shift := fun t j => waveShear π ((digitsOf t (u t j)).map letters).prod
  have heq (t) : (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) •
      (shift t j * (waveShear π correction).map C + (lift t (u t j)).map C)) + (c t).map C =
      (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) •
      (shift t j * (waveShear π correction).map C + (0 : Matrix X X F).map C)) + (c' t).map C :=
    absorb_lift (waveIndices x) (w t) (shift t) (waveShear π correction) (c t) (fun j => lift t (u t j))
  unfold shift at heq
  dsimp only
  rw [funext heq]
  refine polynomial_word_register_model (r := r + (waveIndices x).card * liftRank)
    letters encode U r₁ x bound B₁ b₁ α B τ a scale out input w c' digitsOf u π correction
    (fun _ _ => 0) fiber hB hα hb₁ hk hu hmem hrep (fun _ _ => 0)
    (by intros; simp) R δ hd ?_ ?_ ?_ ?_ coreBound cap entryBound budget digits width hb hR hc ?_
    (fun t => absorbed_lift_rank τ (waveIndices x) (w t) (c t) (fun j => lift t (u t j))
      (hrank t) (hlift t))
    hn hcorrection hcost hwidth hbudget hleft hright hcap hentry hdigits tolerance htol
  · intro t
    apply le_trans _ he
    conv_rhs => rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [hlen t j hj]
    have : 0 ≤ B := by linarith
    exact mul_le_mul_of_nonneg_right (hw t j τ) (by positivity)
  · intro t i l
    rw [← heq t]
    have ht := stationSize τ (waveIndices x) (w t)
      (fun j => (waveShear π ((digitsOf t (u t j)).map letters).prod *
        (waveShear π correction).map C + (lift t (u t j)).map C : Matrix X X (MvPolynomial W F)).map (eval a)) (c t)
      (fun j _ => hw t j τ) (fun j hj => hop t j hj) (hc₀ t τ) i l
    apply le_trans _ hRop
    refine add_le_add ?_ le_rfl
    simpa only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, map_add, map_sum, map_mul, eval_C] using ht
  · intro i j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_mul hscale (ho τ i j) (norm_nonneg _) ((norm_nonneg _).trans hscale)).trans hRo
  · exact fun i j => (hi τ i j).trans hRi
  · intro t
    apply le_trans _ hcore
    conv_rhs => rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [hlen t j hj]
    exact mul_le_mul_of_nonneg_right (hw t j τ) (by positivity)
end Q484.General

