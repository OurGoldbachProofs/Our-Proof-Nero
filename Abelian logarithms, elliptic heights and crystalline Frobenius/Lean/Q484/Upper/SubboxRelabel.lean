import Q484.Smooth.GlobalPhysicalRelabel

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Corners
open scoped NumberField
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
noncomputable section

private theorem relabelRank {J R r t a b c : ℕ} (hj : 0 < J)
    (hs : 4*R^3*t ≤ J) (hk : J*r ≤ a*(t*b)) (he : a = c) :
    4*R^3*r ≤ c*b := by
  subst c
  apply Nat.le_of_mul_le_mul_left _ hj
  calc
    J*(4*R^3*r) = 4*R^3*(J*r) := by ring
    _ ≤ 4*R^3*(a*(t*b)) := Nat.mul_le_mul_left _ hk
    _ = (4*R^3*t)*(a*b) := by ring
    _ ≤ J*(a*b) := Nat.mul_le_mul_right _ hs

variable {α β σ K G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N : ℕ} [NeZero N]

set_option maxHeartbeats 9400000 in
theorem subboxRelabel (τ : K →+* ℂ) (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (κ : (ZMod N)ˣ) (g : Matrix (Fin d) (Fin d) (ZMod N))
    (ζ : K) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (M D : α → Matrix (Fin d) (Fin d) ℂ) (q q' : α × β → G → Fin d → ZMod N)
    (hq : ∀ r a j, ∑ i, q' r a i * g i j = (κ : ZMod N) * q r a j)
    (hDM : ∀ r, D r * M r = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (hD : ∀ r i j, ‖D r i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (E : Matrix ↥(allSelections α (β × Fin d)) σ ℂ) (hv : ∀ c j, τ (v c j) = E c j)
    (den : ℕ) (hden : ∀ i j, (den : K) * v i j ∈ (integralClosure ℤ K).toSubring)
    {bound : ℝ} (hb : 0 ≤ bound) (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ bound)
    (P P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (e : Subtype P₀ ≃ Subtype P) (he : ∀ l, (e l).val = globalRelabel κ g l.val)
    (hJ : 0 < J) (R : ℕ)
    (hsize : 4*R^3*Fintype.card (α × β)*d*(L+full.card*(m-1)) ≤ J) :
    ∃ ζ' : K, τ ζ' = ZMod.stdAddChar (1 : ZMod N) ∧
    let Λ := Subtype P
    let A := RetainedBox full m L
    let C := multiJointC A (fun r : α × β => simplexSampleU τ (χ r) J (M r.1) (q' r))
    let D₁ := multiJointD A (fun r : α × β => simplexSampleD τ (χ r) J (D r.1) (q' r))
    let f := e.prodCongr (Equiv.refl ((A × (α × β → G)) × (α × β → JetIndex d J)))
    let U := (globalBlocksC Λ C).submatrix f id
    let V := (globalBlocksD Λ D₁).submatrix id f
    U * V = 1 ∧ V * U = 1 ∧
    (∀ i j, ‖U i j‖ ≤ Real.exp (J * H) ^ Fintype.card (α × β)) ∧
    (∀ i j, ‖V i j‖ ≤ simplexLoss d J B ^ Fintype.card (α × β)) ∧
    ∀ s : ℤ, s = 1 ∨ s = -1 →
    let Z := fun l : Subtype P₀ => globalJet full m L J (fun i j => (s : K) * v i j) χ (ζ ^ s) q l.val
    let W := fun p : Λ × (α × β → JetIndex d J × G) =>
      globalJetIdeal τ full m L J ((s : ℂ) • E) (ζ' ^ s) (fun r => M r.1) q' p.1.val p.2
    4*R^3*((globalBlocks Z).map τ - U * Matrix.blockDiagonal W * V).rank ≤
      Fintype.card (Subtype P₀ × ((A × (α × β → G)) × (α × β → JetIndex d J))) := by
  have step (s : ℤ) (hs : s = 1 ∨ s = -1) :=
    globalPhysicalRelabel τ hd full m L J v χ hχ κ g ζ hζ s hs
      (fun r => M r.1) (fun r => D r.1) q q' hq (fun r => hDM r.1)
      hB (fun r => hM r.1) (fun r => hD r.1) hH hr E hv den hden hb hall P P₀ e he hJ
  obtain ⟨ζ', hζ', _, _, hUV, hVU, hU, hV, _⟩ := step 1 (Or.inl rfl)
  refine ⟨ζ', hζ', hUV, hVU, hU, hV, ?_⟩
  intro s hs Z W
  obtain ⟨ζ₁, hζ₁, _, _, _, _, _, _, hk⟩ := step s hs
  have heq : ζ₁ = ζ' := τ.injective (hζ₁.trans hζ'.symm)
  subst ζ₁
  rw [Fintype.card_prod]
  exact relabelRank (R := R) hJ (by simpa only [mul_assoc] using hsize)
    hk (Fintype.card_congr e.symm)

end
end Q484.Upper
