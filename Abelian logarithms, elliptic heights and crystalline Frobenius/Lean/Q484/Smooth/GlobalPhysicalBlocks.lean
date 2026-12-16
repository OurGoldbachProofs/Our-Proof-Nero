import Q484.Smooth.GlobalPhysical
import Q484.Smooth.GlobalBlocksBounds
namespace Q484.Smooth
open Q484.Compression Q484.Corners
open scoped NumberField
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
noncomputable section
variable {α β σ K G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N : ℕ} [NeZero N]

set_option maxHeartbeats 9400000 in
theorem globalPhysicalBlocks (τ : K →+* ℂ) (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (ζ : K) (hζ : ζ ^ N = 1)
    (M D : α × β → Matrix (Fin d) (Fin d) ℂ) (q : α × β → G → Fin d → ZMod N)
    (hDM : ∀ r, D r * M r = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (hD : ∀ r i j, ‖D r i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (E : Matrix ↥(allSelections α (β × Fin d)) σ ℂ) (hv : ∀ c j, τ (v c j) = E c j)
    (den : ℕ) (hden : ∀ i j, (den : K) * v i j ∈ (integralClosure ℤ K).toSubring)
    {bound : ℝ} (hb : 0 ≤ bound) (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ bound)
    (P : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)] (hJ : 0 < J) :
    let Λ := Subtype P
    let A := RetainedBox full m L
    let T := L + full.card * (m-1)
    let C := multiJointC A (fun r => simplexSampleU τ (χ r) J (M r) (q r))
    let R := multiJointD A (fun r => simplexSampleD τ (χ r) J (D r) (q r))
    let Z := fun l : Λ => globalJet full m L J v χ ζ q l.val
    let W := fun p : Λ × (α × β → JetIndex d J × G) =>
      globalJetIdeal τ full m L J E ζ M q p.1.val p.2
    (∀ i j, IdealClears (Ideal.span {((Fintype.card (α × β → G) * den ^ T * T.factorial : ℕ) : 𝓞 K)})
      (globalBlocks Z i j)) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (globalBlocks Z i j)‖ ≤
      (1 + Fintype.card ↥(allSelections α (β × Fin d)) * (Fintype.card σ : ℝ) * bound *
      (1 + J : ℝ)^Fintype.card (α × β)) ^ T) ∧
    globalBlocksC Λ C * globalBlocksD Λ R = 1 ∧ globalBlocksD Λ R * globalBlocksC Λ C = 1 ∧
    (∀ i j, ‖globalBlocksC Λ C i j‖ ≤ Real.exp (J * H) ^ Fintype.card (α × β)) ∧
    (∀ i j, ‖globalBlocksD Λ R i j‖ ≤ simplexLoss d J B ^ Fintype.card (α × β)) ∧
    J * ((globalBlocks Z).map τ - globalBlocksC Λ C * Matrix.blockDiagonal W * globalBlocksD Λ R).rank ≤
      Fintype.card Λ * (Fintype.card (α × β) * d * T * Fintype.card
        ((A × (α × β → G)) × (α × β → JetIndex d J))) := by
  intro Λ A T C R Z W
  have h := globalPhysical τ hd full m L J v χ hχ ζ hζ M D q hDM hB hM hD hH hr E hv den hden hb hall
  obtain ⟨_,_,hcr,hrc,hc,hr',_⟩ := h 0
  obtain ⟨hu,hw⟩ := globalBlocks_inverse Λ C R hcr hrc
  obtain ⟨hc',hr''⟩ := globalBlocks_bounds Λ C R hc hr'
  refine ⟨globalBlocks_den Λ Z (fun l => (h l.val).1), ?_, hu, hw, hc', hr'', ?_⟩
  · rintro ψ ⟨l,i⟩ ⟨l',j⟩
    by_cases he : l = l'
    · subst l'
      simpa only [globalBlocks, Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply, if_true, Z]
        using (h l.val).2.1 ψ i j
    · simp only [globalBlocks, Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply, if_neg he,
        map_zero, norm_zero]
      positivity
  · let n := Fintype.card (α × β) * d * T * Fintype.card
        ((A × (α × β → G)) × (α × β → JetIndex d J))
    have hk := globalBlocks_rank τ Z W C R (r := n / J) (fun l => by
      apply (Nat.le_div_iff_mul_le hJ).mpr
      rw [mul_comm]
      exact (h l.val).2.2.2.2.2.2)
    refine (Nat.mul_le_mul_left J hk).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le n J)

end
end Q484.Smooth

