import Q484.Signed.CMMarkActualLetter
import Q484.Signed.CMMarkJointResidual

namespace Q484.Signed
open Q484.Smooth Q484.Compression Q484.Corners Q484.HeightGrid Q484.Upper MvPolynomial
open scoped Classical

variable {α β δ F G Ξ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype δ] [DecidableEq δ] [Field F] [NumberField F]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset δ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)
    (raw : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
    (w : ↥(allSelections α (β × Fin d)) → δ → F)
    (χ : α × β → G → G →* Fˣ) (ζ : F) (Q : α × β → G → Fin d → ZMod N)
    {I T K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Nonempty (MarkParam I T)] [CharZero K] (σ : F →+* K)
    {c : I → F} {φ : MvPolynomial (MarkParam I T) F →+* K} {R : MarkParam I T → ℝ}
    {base factor cut : ℕ}

set_option maxHeartbeats 3000000 in
theorem cm_mark_letter_residual (deg jet : α × β → ℕ) (B ε : ℝ)
    (hR : ∀ i, 0 ≤ R i) (hB : 1 ≤ B) (hε : 0 ≤ ε) (hεB : ε ≤ B)
    (D : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (shift : ∀ l, (∃ z, letter l = Sum.inl z) → ∀ a,
      MatrixExpansion c φ R base N factor cut (deg a) (jet a) B (D (l,a)))
    (err : ∀ l, (∃ z, letter l = Sum.inl z) → ∀ a i j,
      ‖σ (raw (l,a) i j) - D (l,a) i j‖ ≤ ε)
    (bound : ∀ l, (∃ z, letter l = Sum.inl z) → ∀ a i j, ‖D (l,a) i j‖ ≤ B)
    (den : ℕ) (hw : ∀ i j, (den : F) * w i j ∈ (integralClosure ℤ F).toSubring)
    (hζ : ζ ^ N = 1) (hφ : ∀ x, φ (C x) = σ x)
    {u v : ℕ}
    (hu : u ≤ (∑ a, deg a) + ∑ a, jet a) (hv : v ≤ (∑ a, deg a) + ∑ a, jet a)
    (l : Ξ) :
    let t := J + full.card * (m-1)
    let D := Fintype.card (α × β → G) * den ^ t * t.factorial
    t ≤ ∑ a, jet a → Fintype.card (α × β → G) * den ^ t ∣ base^u * N^v →
    1 ≤ ‖(D : K)‖ * B ^ Fintype.card (α × β) →
    ∃ model : Matrix (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀)))
      (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))) K, MatrixExpansion c φ R base N factor cut (∑ a, deg a) (∑ a, jet a)
      (B ^ Fintype.card (α × β)) model ∧
      ∀ i j, ‖σ (letterBlocks P₀ full m J J₀ letter s raw w χ ζ Q l i j) - model i j‖ ≤
        ε * B ^ Fintype.card (α × β) := by
  intro t budget ht hd loss
  have hB₀ := zero_le_one.trans hB
  cases he : letter l with
  | inr mask =>
    have e := cm_mark_jet P₀ full m J J₀ letter s raw w χ ζ Q l mask he den hw hζ
      c φ R σ hφ (base := base) (factor := factor) (cut := cut) (deg := ∑ a, deg a)
      (jet := ∑ a, jet a) hu hv (pow_nonneg hB₀ _) ht hd loss
    refine ⟨_,e,?_⟩
    intro i j
    simp only [Matrix.map_apply,sub_self,norm_zero]
    positivity
  | inl z =>
    rw [letterBlocks_left P₀ full m J J₀ letter s raw w χ ζ Q l z he]
    let T := RetainedBox full m J
    let U := fun a => D (l,a)
    refine ⟨globalBlocks (fun _ : Subtype P₀ => globalShiftJointField T U),?_,?_⟩
    · apply cm_mark_global_blocks
      intro _
      simpa only [Finset.prod_const, Finset.card_univ] using
        cm_mark_joint_local T U deg jet (fun _ => B) (shift l ⟨z,he⟩) hR (fun _ => hB₀)
    · rintro ⟨a,i⟩ ⟨b,j⟩
      by_cases eq : a = b
      · subst b
        simp [globalBlocks,Matrix.blockDiagonal_apply]
        simpa only [Fintype.card_prod] using cm_mark_joint_residual T (fun t => raw (l,t)) σ U ε B
          (err l ⟨z,he⟩) (bound l ⟨z,he⟩) hε hεB hB i j
      · simp [globalBlocks,Matrix.blockDiagonal_apply,eq]
        <;> positivity

end Q484.Signed
