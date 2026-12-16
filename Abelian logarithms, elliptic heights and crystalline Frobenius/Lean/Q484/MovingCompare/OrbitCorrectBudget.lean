import Q484.MovingCompare.OrbitLetters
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

theorem OrbitLetters.correct_budget (v : OrbitLetters τ g x Z digits)
    (U : Matrix X X K) {dim cap pad : ℕ} {R B B₁ : ℝ}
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
    (hpad : Fintype.card ((v.H × v.A) × v.I) - Fintype.card X = pad) :
    let w := v.correct U
    ∀ t z, ((digits t z).map fun a => (w.error a).rank).sum ≤ cap ∧
      (if (digits t z).isEmpty then Fintype.card ((w.H × w.A) × w.I) - Fintype.card X else 0) +
        ((digits t z).map w.cost).sum ≤ cap := by
  intro w
  change ∀ t z, ((digits t z).map fun a => (w.error a).rank).sum ≤ cap ∧
      (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X else 0) +
        ((digits t z).map v.cost).sum ≤ cap
  rw [hpad]
  refine stream_cap hR hall encode digits hl ha (fun a => (w.error a).rank) v.cost ?_ ?_
  · intro t a h
    have he := v.correct_rank U (encode t a)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he)
      (pow_nonneg (zero_le_one.trans hR) 31)).trans ?_
    rw [Nat.cast_add,add_mul,mul_add]
    exact add_le_add (hm t a h) hr
  · intro t a h
    exact (hc t a h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) (by positivity))

end
end Q484.MovingCompare
