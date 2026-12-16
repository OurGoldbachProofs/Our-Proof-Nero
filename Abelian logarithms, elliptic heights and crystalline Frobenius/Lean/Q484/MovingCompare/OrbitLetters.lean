import Q484.MovingCompare.CorrectEncoded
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

/-- Original-basis data before selecting arithmetic precision and rank budgets. -/
structure OrbitLetters (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
    (x : ℝ) (Z : Ξ → Matrix X X K) (digits : Fin (m*s) × Bool → ℤ → List Ξ) where
  A : Type
  I : Type
  H : Type
  [finA : Fintype A]
  [decA : DecidableEq A]
  [finI : Fintype I]
  [decI : DecidableEq I]
  [neI : Nonempty I]
  [finH : Fintype H]
  [decH : DecidableEq H]
  core : Ξ → Matrix X X ℂ
  error : Ξ → Matrix X X ℂ
  ε : Ξ → Matrix X X ℂ
  i : Matrix ((H × A) × I) X ℂ
  p : Matrix X ((H × A) × I) ℂ
  hip : p * i = 1
  M : Ξ → A → Matrix H H ℂ
  cost : Ξ → ℕ
  digitSize : ℝ
  digitError : ℝ
  matrixSize : ℝ
  hDigit : 1 ≤ digitSize
  hError : 0 ≤ digitError
  split : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ a ∈ digits t z,
    (Z a).map (orbitEmbedding τ g) = core a + error a + ε a ∧
    ∀ j l, ‖core a j l‖ ≤ digitSize ∧ ‖core a j l + ε a j l‖ ≤ digitSize ∧
      ‖ε a j l‖ ≤ digitError
  grid : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ a ∈ digits t z,
    (i * core a * p - repeatedBlock I (Matrix.blockDiagonal (M a))).rank ≤ cost a
  hM : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ a ∈ digits t z,
    ∀ b j l, ‖M a b j l‖ ≤ matrixSize
  U : ℝ
  V : ℝ
  hU : ∀ x y, ‖i x y‖ ≤ U
  hV : ∀ x y, ‖p x y‖ ≤ V

attribute [instance] OrbitLetters.finA OrbitLetters.decA OrbitLetters.finI OrbitLetters.decI
  OrbitLetters.neI OrbitLetters.finH OrbitLetters.decH

variable {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}

def OrbitLetters.correct (v : OrbitLetters τ g x Z digits) (corr : Matrix X X K) :
    OrbitLetters τ g x (fun a => Z a * corr) digits := by
  let φ := (orbitEmbedding τ g).toRingHom
  let L := fun a => v.error a + (Z a * (corr - 1)).map φ
  refine {v with error := L, split := ?_}
  intro t z hz a ha
  obtain ⟨he,h⟩ := v.split t z hz a ha
  refine ⟨?_,h⟩
  have eq : (Z a * (corr-1)).map φ = (Z a * corr).map φ - (Z a).map φ := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
  change (Z a * corr).map φ = _
  change (Z a).map φ = _ at he
  unfold L
  rw [eq,he]
  abel

theorem OrbitLetters.correct_rank (v : OrbitLetters τ g x Z digits) (corr : Matrix X X K)
    (a : Ξ) : ((v.correct corr).error a).rank ≤ (v.error a).rank + (1-corr).rank := by
  let φ := (orbitEmbedding τ g).toRingHom
  change (v.error a + (Z a * (corr - 1)).map φ).rank ≤ _
  have h : (corr-1).rank ≤ (1-corr).rank := by
    have e : (-1 : Matrix X X K) * (1-corr) = corr-1 := by rw [neg_mul, Matrix.one_mul]; abel
    have h := Matrix.rank_mul_le_right (-1 : Matrix X X K) (1-corr)
    rw [e] at h
    exact h
  exact (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add le_rfl
    ((mapped_rank_le _ φ).trans ((Matrix.rank_mul_le_right _ _).trans h)))

end
end Q484.MovingCompare
