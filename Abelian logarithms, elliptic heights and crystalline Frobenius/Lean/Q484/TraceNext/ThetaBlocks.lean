import Q484.Smooth.GlobalPhysicalBlocks

namespace Q484.TraceNext
open Q484.Smooth Q484.Compression Q484.Corners
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
noncomputable section

set_option maxHeartbeats 5500000 in
private theorem thetaSimplex {σ G R α K : Type*} [Field K] [CharZero K] (τ : K →+* ℂ)
    [Fintype σ] [DecidableEq σ] [Group G] [Fintype G] [DecidableEq G]
    [Fintype R] [DecidableEq R] [Fintype α]
    {d N : ℕ} [NeZero N] (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (v : α → σ → K) (pattern : α → R → Option (Fin d))
    (χ : R → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (μ : RetainedBox full m L → (R → G) → K)
    (M D : R → Matrix (Fin d) (Fin d) ℂ) (q : R → G → Fin d → ZMod N)
    (hDM : ∀ r, D r * M r = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (hD : ∀ r i j, ‖D r i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (qPhase : (R → JetIndex d J × G) → ℂ × (σ → ℂ))
    (hμ : ∀ a (f : R → JetIndex d J × G), τ (μ a (fun r => (f r).2)) = Complex.exp (qPhase f).1)
    (hq : ∀ f, (qPhase f).2 = ∑ i, (∏ r, ((multiJetWord pattern i r).map
      (simplexNode (M r) (q r (f r).2) (f r).1)).prod) • (fun j => τ (v i j)))
    :
    let w := multiJetWord pattern
    let A := RetainedBox full m L
    let T := L + full.card * (m-1)
    let C := multiJointC A (fun r => simplexSampleU τ (χ r) J (M r) (q r))
    let E := multiJointD A (fun r => simplexSampleD τ (χ r) J (D r) (q r))
    C * E = 1 ∧ E * C = 1 ∧
    (∀ i j, ‖C i j‖ ≤ Real.exp (J * H) ^ Fintype.card R) ∧
    (∀ i j, ‖E i j‖ ≤ simplexLoss d J B ^ Fintype.card R) ∧
    J * ((jetLetter full m L J v w (multiCharacter χ) μ).map τ -
      C * Matrix.blockDiagonal (fun f => phaseAction full m L (qPhase f)) * E).rank ≤
      Fintype.card R * d * T * Fintype.card ((A × (R → G)) × (R → JetIndex d J)) := by
  let V : R → Matrix G (JetIndex d J × G) ℂ :=
    fun r => Matrix.of fun b f => simplexP τ (χ r) b f.2
  have hs (r : R) := simplexSamplePair τ (χ r) J (M r) (D r) (q r)
    (hχ r) (hDM r) hB (hM r) (hD r) hH hr
  intro w A T C E
  exact multiJointRank (F := JetIndex d J × G) τ hd full m L J v w
    (multiJetWord_length pattern) (multiCharacter χ)
    (multiCharacter_injective χ hχ) μ (fun f r => (f r).2) V
    (multiCharacter_eval τ χ (fun _ (f : JetIndex d J × G) => f.2) V (fun _ _ _ => rfl))
    (fun r f => simplexNode (M r) (q r f.2) f.1) qPhase hμ hq
    (fun r => simplexSampleU τ (χ r) J (M r) (q r))
    (fun r => simplexSampleD τ (χ r) J (D r) (q r))
    (fun r => (hs r).1) (fun r => (hs r).2.1)
    (b := Real.exp (J * H)) (c := simplexLoss d J B)
    (fun r => (hs r).2.2.1) (fun r => (hs r).2.2.2.1) (fun r => (hs r).2.2.2.2)


variable {α β σ K G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
    [Group G] [Fintype G] [DecidableEq G] {d N : ℕ} [NeZero N]

set_option maxHeartbeats 6200000 in
private theorem thetaPhysical (τ : K →+* ℂ) (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (ζ : K) (hζ : ζ ^ N = 1)
    (M D : α × β → Matrix (Fin d) (Fin d) ℂ) (q : α × β → G → Fin d → ZMod N)
    (hDM : ∀ r, D r * M r = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (hD : ∀ r i j, ‖D r i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (E : Matrix ↥(allSelections α (β × Fin d)) σ ℂ) (hv : ∀ c j, τ (v c j) = E c j)
    (l : ↥(allSelections α (β × Fin d)) → ZMod N) :
    let A := RetainedBox full m L
    let T := L + full.card * (m-1)
    let C := multiJointC A (fun r => simplexSampleU τ (χ r) J (M r) (q r))
    let R := multiJointD A (fun r => simplexSampleD τ (χ r) J (D r) (q r))
    let Z := globalJet full m L J v χ ζ q l
    C * R = 1 ∧ R * C = 1 ∧
    (∀ i j, ‖C i j‖ ≤ Real.exp (J * H) ^ Fintype.card (α × β)) ∧
    (∀ i j, ‖R i j‖ ≤ simplexLoss d J B ^ Fintype.card (α × β)) ∧
    J * (Z.map τ - C * Matrix.blockDiagonal (globalJetIdeal τ full m L J E ζ M q l) * R).rank ≤
      Fintype.card (α × β) * d * T * Fintype.card ((A × (α × β → G)) × (α × β → JetIndex d J)) := by
  intro A T C R Z
  let z := fun (f : α × β → JetIndex d J × G) r => simplexNode (M r) (q r (f r).2) (f r).1
  let y := fun (g : α × β → G) r => q r (g r)
  let μ := fun (_ : A) g => ζ ^ (globalResidue l (y g)).val
  let phaseF := fun (f : α × β → JetIndex d J × G) => globalSymbol τ v ζ l (z f) (y (fun r => (f r).2))
  have heq : globalJetIdeal τ full m L J E ζ M q l = fun f => phaseAction full m L (phaseF f) :=
    funext fun f => (globalSymbol_matrix τ v full m L E hv ζ hζ l (z f) (y (fun r => (f r).2))).symm
  rw [heq]
  exact thetaSimplex τ hd full m L J v pattern χ hχ μ M D q hDM hB hM hD hH hr phaseF
    (fun _ f => (globalSymbol_exp τ v ζ hζ l (z f) (y (fun r => (f r).2))).symm)
    (fun f => globalDirection_word τ v (z f))


set_option maxHeartbeats 9400000 in
theorem thetaBlocks (τ : K →+* ℂ) (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (ζ : K) (hζ : ζ ^ N = 1)
    (M D : α × β → Matrix (Fin d) (Fin d) ℂ) (q : α × β → G → Fin d → ZMod N)
    (hDM : ∀ r, D r * M r = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (hD : ∀ r i j, ‖D r i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (E : Matrix ↥(allSelections α (β × Fin d)) σ ℂ) (hv : ∀ c j, τ (v c j) = E c j)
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
    globalBlocksC Λ C * globalBlocksD Λ R = 1 ∧ globalBlocksD Λ R * globalBlocksC Λ C = 1 ∧
    (∀ i j, ‖globalBlocksC Λ C i j‖ ≤ Real.exp (J * H) ^ Fintype.card (α × β)) ∧
    (∀ i j, ‖globalBlocksD Λ R i j‖ ≤ simplexLoss d J B ^ Fintype.card (α × β)) ∧
    J * ((globalBlocks Z).map τ - globalBlocksC Λ C * Matrix.blockDiagonal W * globalBlocksD Λ R).rank ≤
      Fintype.card Λ * (Fintype.card (α × β) * d * T * Fintype.card
        ((A × (α × β → G)) × (α × β → JetIndex d J))) := by
  intro Λ A T C R Z W
  have h := thetaPhysical τ hd full m L J v χ hχ ζ hζ M D q hDM hB hM hD hH hr E hv
  obtain ⟨hcr,hrc,hc,hr',_⟩ := h 0
  obtain ⟨hu,hw⟩ := globalBlocks_inverse Λ C R hcr hrc
  obtain ⟨hc',hr''⟩ := globalBlocks_bounds Λ C R hc hr'
  refine ⟨hu, hw, hc', hr'', ?_⟩
  · let n := Fintype.card (α × β) * d * T * Fintype.card
        ((A × (α × β → G)) × (α × β → JetIndex d J))
    have hk := globalBlocks_rank τ Z W C R (r := n / J) (fun l => by
      apply (Nat.le_div_iff_mul_le hJ).mpr
      rw [mul_comm]
      exact (h l.val).2.2.2.2)
    refine (Nat.mul_le_mul_left J hk).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le n J)


end
end Q484.TraceNext
