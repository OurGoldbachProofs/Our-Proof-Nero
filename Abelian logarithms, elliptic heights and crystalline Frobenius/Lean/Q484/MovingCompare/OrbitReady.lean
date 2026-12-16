import Q484.MovingCompare.OrbitRealize
import Q484.MovingCompare.OrbitCorrectBudget
import Q484.MovingCompare.OrbitRoundLoss
namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]


variable {Ξ : Type}

variable {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}

theorem OrbitLetters.ready (v : OrbitLetters τ g x Z digits)
    {bits r d u cap M₀ T₀ : ℕ} {W precision : ℝ}
    (U : Matrix X X K) {dim pad : ℕ} {R B B₁ : ℝ}
    {j M : ℕ} (hR : 1 ≤ R) (hall : ∀ {Ω : Type} (word : List Ω) (model cost : Ω → ℕ),
      (∀ a ∈ word, (model a:ℝ) * R^31 ≤ dim * (B + B₁)) →
      (∀ a ∈ word, (cost a:ℝ) * R^31 ≤ dim * (B + B₁)) →
      (word.length:ℝ) ≤ ((j * (3 * 2^j) : ℕ) : ℝ) * R →
      (word.map model).sum ≤ cap ∧ ((if word.isEmpty then pad else 0) + (word.map cost).sum) ≤ cap)
    (encode : Fin (m*s) × Bool → ((Fin j → ℤ) ⊕ Finset (Fin j)) → Ξ)
    (hl : ∀ t u, (digits t u).length ≤ j * (3 * 2^j))
    (ha : ∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter M l ∧ encode t l = a)
    (hm : ∀ t a, boundedLetter M a → ((v.error (encode t a)).rank:ℝ) * R^31 ≤ dim * B)
    (hc : ∀ t a, boundedLetter M a → (v.cost (encode t a):ℝ) * R^31 ≤ dim * B)
    (hb : 0 ≤ B₁) (hr : ((1-U).rank:ℝ) * R^31 ≤ dim * B₁)
    (hpad : Fintype.card ((v.H × v.A) × v.I) - Fintype.card X = pad)
    (hW : 1 ≤ W) (hu : 1 ≤ (u:ℝ)) (hn : m*s+1 ≤ u)
    (hprec : 200*(u:ℝ)*(W*R) ≤ precision)
    (hhR : 32 ≤ R) (hprec' : 2*precision ≤ precision*R)
    (hrd : r ≤ 2^u) (hu' : (u:ℝ) ≤ W) (hm' : (M₀:ℝ) ≤ W) (ht' : (T₀:ℝ) ≤ 2*W)
    (hdim : (Fintype.card X:ℝ) ≤ 2^W)
    (hentry : (Fintype.card (Entry (m*s) d):ℝ) ≤ 2^W)
    (hwave : ((waveIndices x).card:ℝ) ≤ 2^W)
    (hh : (Fintype.card v.H:ℝ) ≤ 2^W)
    (hstate : (Fintype.card (RoundState (Fintype.card v.A) v.I v.H):ℝ) ≤ 2^W)
    (hU₀ : 0 ≤ v.U) (hU : v.U ≤ 2^(precision/3))
    (hV₀ : 0 ≤ v.V) (hV : v.V ≤ 2^(precision/3))
    (hM₀ : 0 ≤ v.matrixSize) (hM : v.matrixSize ≤ 2^W)
    (hsize : v.digitSize ≤ 2^W) (herr : v.digitError ≤ 2^(-(precision*R)))
    (hlen : j*(3*2^j) ≤ u) :
    ∃ w : ShiftWord τ g x (fun a => Z a * U) digits bits r ((2:ℝ)^W)
        ((r:ℝ) * (1 + 2 / (2:ℝ)^bits) * (2^(2*u+2*M₀+T₀+1) + 2 / (2:ℝ)^bits))
        (2^M₀ + 2 / (2:ℝ)^bits) precision ⌈precision⌉₊ d,
      Fintype.card w.A = Fintype.card v.A ∧ Fintype.card w.I = Fintype.card v.I ∧
      Fintype.card w.H = Fintype.card v.H ∧ w.q = cap ∧ w.w = cap := by
  obtain ⟨hB,hB',hT,hEnd⟩ := orbit_round_loss (bits := bits) hrd hu' hm' ht' hW hhR
  have hW' : 1 ≤ W*R := one_le_mul_of_one_le_of_one_le hW hR
  have he : v.digitError ≤ (2:ℝ)^(-2*precision) :=
    herr.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hprec']))
  exact (v.correct U).realize hW' hu hn hprec le_rfl (Nat.le_ceil precision) hB hB' hT hEnd
    (hdim.trans hB') (hentry.trans hB') (hwave.trans hB') (hh.trans hB') (hstate.trans hB')
    hU₀ hU hV₀ hV hM₀ (hM.trans hB') (hsize.trans hB') (he.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by have hp : 0 ≤ precision := (by positivity : 0 ≤ 200*(u:ℝ)*(W*R)).trans hprec; linarith)))
    (fun t z => (hl t z).trans hlen) (v.correct_budget U hR hall encode hl ha hm hc hb hr hpad)

end
end Q484.MovingCompare
