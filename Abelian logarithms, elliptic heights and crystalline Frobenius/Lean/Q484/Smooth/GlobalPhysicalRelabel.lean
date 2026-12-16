import Q484.Smooth.GlobalPhysicalBlocks
import Q484.Smooth.GlobalSignArithmetic
import Q484.Smooth.GlobalReindex
import Q484.Smooth.GlobalJetRelabel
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
theorem globalPhysicalRelabel (τ : K →+* ℂ) (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (κ : (ZMod N)ˣ) (g : Matrix (Fin d) (Fin d) (ZMod N))
    (ζ : K) (hζ : τ ζ = ZMod.stdAddChar κ.val) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (M D : α × β → Matrix (Fin d) (Fin d) ℂ) (q q' : α × β → G → Fin d → ZMod N)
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
    (hJ : 0 < J) :
    ∃ ζ' : K, τ ζ' = ZMod.stdAddChar (1 : ZMod N) ∧
    let Λ := Subtype P
    let A := RetainedBox full m L
    let T := L + full.card * (m-1)
    let C := multiJointC A (fun r => simplexSampleU τ (χ r) J (M r) (q' r))
    let R := multiJointD A (fun r => simplexSampleD τ (χ r) J (D r) (q' r))
    let Z := fun l : Subtype P₀ => globalJet full m L J (fun i j => (s : K) * v i j) χ (ζ ^ s) q l.val
    let f := e.prodCongr (Equiv.refl ((A × (α × β → G)) × (α × β → JetIndex d J)))
    let U := (globalBlocksC Λ C).submatrix f id
    let V := (globalBlocksD Λ R).submatrix id f
    let W := fun p : Λ × (α × β → JetIndex d J × G) =>
      globalJetIdeal τ full m L J ((s : ℂ) • E) (ζ' ^ s) M q' p.1.val p.2
    (∀ i j, IdealClears (Ideal.span {((Fintype.card (α × β → G) * den ^ T * T.factorial : ℕ) : 𝓞 K)})
      (globalBlocks Z i j)) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (globalBlocks Z i j)‖ ≤
      (1 + Fintype.card ↥(allSelections α (β × Fin d)) * (Fintype.card σ : ℝ) * bound *
      (1 + J : ℝ)^Fintype.card (α × β)) ^ T) ∧
    U * V = 1 ∧ V * U = 1 ∧
    (∀ i j, ‖U i j‖ ≤ Real.exp (J * H) ^ Fintype.card (α × β)) ∧
    (∀ i j, ‖V i j‖ ≤ simplexLoss d J B ^ Fintype.card (α × β)) ∧
    J * ((globalBlocks Z).map τ - U * Matrix.blockDiagonal W * V).rank ≤
      Fintype.card Λ * (Fintype.card (α × β) * d * T * Fintype.card
        ((A × (α × β → G)) × (α × β → JetIndex d J))) := by
  obtain ⟨ζ',hζ',_,_⟩ := globalSignedRoot_exists κ τ ζ hζ
  refine ⟨ζ',hζ',?_⟩
  intro Λ A T C R Z f U V W
  let v' := fun i j => (s : K) * v i j
  let Z' := fun l : Λ => globalJet full m L J v' χ (ζ' ^ s) q' l.val
  have hz (l : Subtype P₀) : Z l = Z' (e l) := by
    unfold Z'
    rw [he]
    exact globalJet_relabel full m L J v' χ κ g q q' l.val hq τ ζ ζ' hζ hζ' s
  obtain ⟨hroot,hv',hden',hall'⟩ := globalSignArithmetic τ ζ' hζ' s hs v E hv den hden hall
  obtain ⟨ha,hb',hc,hr',hu,hv'',hk⟩ := globalPhysicalBlocks τ hd full m L J v' χ hχ
    (ζ' ^ s) hroot M D q' hDM hB hM hD hH hr ((s : ℂ) • E) hv' den hden' hb hall' P hJ
  obtain ⟨hU,hV,hW⟩ := globalReindex e Z Z' hz τ (globalBlocksC Λ C) (globalBlocksD Λ R)
    hc hr' (Matrix.blockDiagonal W)
  refine ⟨?_, ?_, hU, hV, fun i j => hu (f i) j, fun i j => hv'' i (f j), ?_⟩
  · intro i j
    rw [globalBlocks_relabel e Z Z' hz]
    exact ha (f i) (f j)
  · intro ψ i j
    rw [globalBlocks_relabel e Z Z' hz]
    exact hb' ψ (f i) (f j)
  · exact (congrArg (fun n => J * n) hW).le.trans hk

end
end Q484.Smooth
