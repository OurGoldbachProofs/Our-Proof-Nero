import Q484.PositiveSection.LetterMask

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Corners Q484.PositiveSection
open scoped NumberField Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {F : Type} [NormedField F]

theorem clearedReceiving {K : Type} [Field K] [NumberField K] (ρ : K →+* F)
    (h : ∀ y : 𝓞 K, ‖ρ (algebraMap (𝓞 K) K y)‖ ≤ 1)
    {n : ℕ} (hn : n ≠ 0) {x : K}
    (hx : IdealClears (Ideal.span {(n : 𝓞 K)}) x) :
    ‖ρ x‖ ≤ ‖ρ (n : K)‖⁻¹ := by
  obtain ⟨y,hy⟩ := hx n (Ideal.subset_span (Set.mem_singleton _))
  rw [map_natCast] at hy
  have hn' : ρ (n : K) ≠ 0 := by
    intro he
    exact (Nat.cast_ne_zero.mpr hn : (n : K) ≠ 0) (ρ.injective (he.trans (map_zero ρ).symm))
  rw [← one_div, le_div_iff₀ (norm_pos_iff.mpr hn'), mul_comm, ← norm_mul, ← map_mul, hy]
  exact h y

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

theorem physicalMaskReceiving (ρ : K →+* F)
    (h : ∀ y : 𝓞 K, ‖ρ (algebraMap (𝓞 K) K y)‖ ≤ 1)
    (L : List Ξ) (hs : ∀ l ∈ L, (letter l).isLeft = false → s l = 1 ∨ s l = -1)
    (hden : ∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1)
    (hχ : ∀ r, Function.Injective (χ r)) (hζ : ζ ^ N = 1) :
    let T := J + full.card * (m-1)
    let n := Fintype.card (α × β → G) * T.factorial
    ∀ l ∈ L, (letter l).isLeft = false → ∀ i j,
      ‖ρ (letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l i j)‖ ≤ ‖ρ (n : K)‖⁻¹ := by
  intro T n l hl he i j
  cases hletter : letter l with
  | inl a => simp [hletter] at he
  | inr mask =>
    have hd := letterMask P₀ full m J J₀ letter s Z₀ w χ ζ Q l mask hletter
      (hs l hl he) hden hall hχ hζ
    have hn : n ≠ 0 := mul_ne_zero Fintype.card_pos.ne' (Nat.factorial_pos T).ne'
    exact clearedReceiving ρ h hn (hd.1 i j)

end Q484.Upper
