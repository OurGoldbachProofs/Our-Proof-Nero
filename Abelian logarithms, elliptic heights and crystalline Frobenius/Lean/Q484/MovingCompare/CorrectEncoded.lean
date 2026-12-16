import Q484.MovingCompare.CorrectCap
import Q484.Smooth.GridDigitBound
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
    {bits r k d : ℕ} {B₀ T R₀ precision : ℝ}
    (v : ShiftWord τ g x Z digits bits r B₀ T R₀ precision k d)

def ShiftWord.correctEncoded (v : ShiftWord τ g x Z digits bits r B₀ T R₀ precision k d)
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
    ShiftWord τ g x (fun a => Z a * U) digits bits r B₀ T R₀ precision k d := by
  refine v.correctCap U hall ?_ ?_ ?_ hb hr hpad
  · intro t u z hz
    obtain ⟨a,h,rfl⟩ := ha t u z hz
    exact hm t a h
  · intro t u z hz
    obtain ⟨a,h,rfl⟩ := ha t u z hz
    exact hc t a h
  · intro t u
    exact (Nat.cast_le.mpr (hl t u)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hR)

end
end Q484.MovingCompare
