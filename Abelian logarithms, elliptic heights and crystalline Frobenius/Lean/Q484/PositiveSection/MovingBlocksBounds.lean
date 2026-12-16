import Q484.General.MovingGlobal
import Q484.PositiveSection.MovingJetBounds

namespace Q484.PositiveSection
open Q484.General Q484.Smooth Q484.Compression Q484.Corners Q484.Upper
open scoped NumberField Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

variable {α β σ K G Ξ V : Type} [Fintype V] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ)
    (s : Ξ → ℤ)
    (w : ↥(allSelections α (β × Fin d)) → σ → MvPolynomial V K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)

theorem movingBlocksBounds (l : Ξ) (hs : s l = 1 ∨ s l = -1)
    (c D : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hden : ∀ i j a, (c : K) * (w i j).coeff a ∈ (integralClosure ℤ K).toSubring)
    (hd : ∀ i j, (w i j).totalDegree ≤ D)
    (hall : ∀ (τ : K →+* ℂ) i j a, ‖τ ((w i j).coeff a)‖ ≤ b)
    (hχ : ∀ r, Function.Injective (χ r)) (hζ : ζ ^ N = 1) :
    let T := J + full.card * (m-1)
    let M := movingBlocks P₀ full m J J₀ s w χ ζ Q l
    (∀ i j a, IdealClears (Ideal.span {((Fintype.card (α × β → G) * (c^T * T.factorial) : ℕ) : 𝓞 K)})
      ((M i j).coeff a)) ∧
    (∀ (τ : K →+* ℂ) i j, simplexMass (MvPolynomial.map τ (M i j)) ≤
      (1 + ((D:ℝ)+1)^Fintype.card V * (Fintype.card ↥(allSelections α (β × Fin d)) *
        (Fintype.card σ : ℝ) * b * (1 + J₀ : ℝ)^Fintype.card (α × β))) ^ T) := by
  intro T M
  let v := fun i j => (MvPolynomial.C (s l : K) : MvPolynomial V K) * w i j
  have hv : ∀ i j a, (c : K) * (v i j).coeff a ∈ (integralClosure ℤ K).toSubring := by
    intro i j a
    rcases hs with hp | hp
    · simpa [v,hp] using hden i j a
    · simpa [v,hp] using (integralClosure ℤ K).toSubring.neg_mem (hden i j a)
  have hd' (i j) : (v i j).totalDegree ≤ D :=
    (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C,zero_add]; exact hd i j)
  have hv' (ψ : K →+* ℂ) (i j a) : ‖ψ ((v i j).coeff a)‖ ≤ b := by
    rcases hs with hp | hp <;> simpa [v,hp] using hall ψ i j a
  have hz : (ζ ^ s l) ^ N = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm (s l), zpow_mul, zpow_natCast, hζ, one_zpow]
  let μ := fun (x : Subtype P₀) (_ : RetainedBox full m J) (g : α × β → G) =>
    (ζ ^ s l) ^ (globalResidue x.val (fun r => Q r (g r))).val
  have hμ (x : Subtype P₀) (a g) : ∃ n : ℕ, n ≠ 0 ∧ μ x a g ^ n = 1 := by
    refine ⟨N, NeZero.ne N, ?_⟩
    dsimp only [μ]
    rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have H := fun x => movingJetBounds full m J J₀ v (multiJetWord pattern) (multiCharacter χ)
    (μ x) (hμ x) (jetCharacter_card (multiCharacter χ) (multiCharacter_injective χ hχ))
    c D b hb hv hd' hv' (multiJetWord_length pattern)
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ a
    by_cases he : x = y
    · subst y
      simpa only [M, movingBlocks, movingGlobalJet, μ, v, T, Matrix.submatrix_apply,
        Prod.swap, Matrix.blockDiagonal_apply, ite_true] using (H x).1 i j a
    · simp only [M, movingBlocks, Matrix.submatrix_apply, Prod.swap,
        Matrix.blockDiagonal_apply, if_neg he, MvPolynomial.coeff_zero]
      exact fun _ _ => ⟨0,by simp⟩
  · rintro ψ ⟨x,i⟩ ⟨y,j⟩
    by_cases he : x = y
    · subst y
      simpa only [M, movingBlocks, movingGlobalJet, μ, v, T, Matrix.submatrix_apply,
        Prod.swap, Matrix.blockDiagonal_apply, ite_true] using (H x).2 ψ i j
    · simp only [M,movingBlocks,Matrix.submatrix_apply,Prod.swap,
        Matrix.blockDiagonal_apply,if_neg he,map_zero]
      simp [simplexMass]
      <;> positivity

#print axioms movingBlocksBounds
end Q484.PositiveSection

