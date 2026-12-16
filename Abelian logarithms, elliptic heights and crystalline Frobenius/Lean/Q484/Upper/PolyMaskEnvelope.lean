import Q484.PositiveSection.ZeroWordMask

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Corners Q484.Local Q484.PositiveSection
open scoped NumberField Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

theorem polyMaskEnvelope {α β σ K G Ξ : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)
    (hs : ∀ l, s l = 1 ∨ s l = -1)
    (hden : ∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1)
    (hχ : ∀ r, Function.Injective (χ r)) (hζ : ζ ^ N = 1) :
    let T := J + full.card * (m-1)
    let den := Fintype.card (α × β → G) * T.factorial
    let B := (1 + Fintype.card ↥(allSelections α (β × Fin d)) * (Fintype.card σ : ℝ) *
      (1 + J₀ : ℝ)^Fintype.card (α × β)) ^ T
    let M := letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q
    jointEnvelope (K := K) (fun z => ∃ l, (letter l).isLeft = false ∧
      ∃ i j, M l i j = z) (Real.log den + Real.log (max 1 B)) ∧
    ∀ τ : K →+* ℂ, ∀ l, (letter l).isLeft = false → ∀ i j, ‖τ (M l i j)‖ ≤ B := by
  intro T den B M
  have right (l : Ξ) (hl : (letter l).isLeft = false) : ∃ mask, letter l = Sum.inr mask := by
    cases he : letter l with
    | inl a => simp [he] at hl
    | inr mask => exact ⟨mask, rfl⟩
  constructor
  · obtain ⟨f,a,hf,ha,hfin,harch,hcost⟩ :=
      zeroWordMask P₀ full m J J₀ letter s Z₀ w χ ζ Q hs hden hall hχ hζ
    refine ⟨f,a,hf,ha,?_,?_,hcost⟩
    · rintro v z ⟨l,hl,hz⟩
      obtain ⟨mask,he⟩ := right l hl
      exact hfin v z ⟨l,mask,he,hz⟩
    · rintro v z ⟨l,hl,hz⟩
      obtain ⟨mask,he⟩ := right l hl
      exact harch v z ⟨l,mask,he,hz⟩
  · intro τ l hl
    obtain ⟨mask,he⟩ := right l hl
    exact (letterMask P₀ full m J J₀ letter s Z₀ w χ ζ Q l mask he
      (hs l) hden hall hχ hζ).2 τ

end Q484.Upper
