import Q484.Upper.LetterBlocks

namespace Q484.PositiveSection
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper
open scoped NumberField Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

variable {α β σ K G Ξ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)

theorem letterMask (l : Ξ) (mask : Finset (Fin k)) (he : letter l = Sum.inr mask)
    (hs : s l = 1 ∨ s l = -1)
    (hden : ∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1)
    (hχ : ∀ r, Function.Injective (χ r)) (hζ : ζ ^ N = 1) :
    let T := J + full.card * (m-1)
    let U := letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l
    (∀ i j, IdealClears (Ideal.span {((Fintype.card (α × β → G) * T.factorial : ℕ) : 𝓞 K)})
      (U i j)) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (U i j)‖ ≤
      (1 + Fintype.card ↥(allSelections α (β × Fin d)) * (Fintype.card σ : ℝ) *
      (1 + J₀ : ℝ)^Fintype.card (α × β)) ^ T) := by
  rw [letterBlocks_right P₀ full m J J₀ letter s Z₀ w χ ζ Q l mask he]
  intro T U
  let v := fun i j => (s l : K) * w i j
  have hv : ∀ i j, ((1 : ℕ) : K) * v i j ∈ (integralClosure ℤ K).toSubring := by
    intro i j
    rcases hs with hp | hp
    · simpa only [v, hp, Int.cast_one, one_mul] using hden i j
    · simpa only [v, hp, Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg] using
        (integralClosure ℤ K).toSubring.neg_mem (hden i j)
  have hv' (ψ : K →+* ℂ) (i j) : ‖ψ (v i j)‖ ≤ 1 := by
    rcases hs with hp | hp <;> simpa [v, hp] using hall ψ i j
  have hz : (ζ ^ s l) ^ N = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm (s l), zpow_mul, zpow_natCast, hζ, one_zpow]
  let μ := fun (x : Subtype P₀) (_ : RetainedBox full m J) (g : α × β → G) =>
    (ζ ^ s l) ^ (globalResidue x.val (fun r => Q r (g r))).val
  have hμ (x : Subtype P₀) (a g) : ∃ n : ℕ, n ≠ 0 ∧ μ x a g ^ n = 1 := by
    refine ⟨N, NeZero.ne N, ?_⟩
    dsimp only [μ]
    rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  constructor
  · apply globalBlocks_den (Subtype P₀)
    intro x i j
    simpa only [globalJet, μ, v, T, one_pow, mul_one] using
      jetLetterDen full m J J₀ v (multiJetWord pattern) (multiCharacter χ)
        (μ x) (hμ x) 1 hv i j
  · rintro ψ ⟨x,i⟩ ⟨y,j⟩
    by_cases hxy : x = y
    · subst y
      simpa only [U, globalBlocks, globalJet, μ, v, T, Matrix.submatrix_apply, Prod.swap,
        Matrix.blockDiagonal_apply, ite_true, mul_one] using
        jetLetterNorm ψ full m J J₀ v (multiJetWord pattern) (multiCharacter χ)
          (μ x) (hμ x) (jetCharacter_card (multiCharacter χ) (multiCharacter_injective χ hχ))
          zero_le_one (hv' ψ) (multiJetWord_length pattern) i j
    · simp only [U, globalBlocks, Matrix.submatrix_apply, Prod.swap,
        Matrix.blockDiagonal_apply, if_neg hxy, map_zero, norm_zero]
      positivity

end Q484.PositiveSection
