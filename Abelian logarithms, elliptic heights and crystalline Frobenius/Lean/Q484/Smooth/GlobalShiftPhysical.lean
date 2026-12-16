import Q484.Upper.SubboxShift
import Q484.Readout.ShiftFixedPhysical
import Q484.Smooth.GlobalShiftIdealBound

namespace Q484.Smooth
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Q484.Upper Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β K : Type} [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)]
    {d N k n : ℕ} [NeZero N]

    {Γ E V : Type} [Group Γ] [AddCommGroup E] [DistribMulAction Γ E]
    [AddCommGroup V] [Module ℂ V]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : Γ, g • (N • Q) = N • Q)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
local notation "G" => Multiplicative (FullGrid (Fin n) N)
local notation "P₁" => ↥((fullSelectionIndices α (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))

private theorem globalShiftOne {X : Type} (d₁ d₂ : DecidableEq X) :
    (letI := d₁; (1 : Matrix X X ℂ)) = (letI := d₂; (1 : Matrix X X ℂ)) := by
  rw [Subsingleton.elim d₁ d₂]

theorem globalShift_physical (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    ∃ χ₀ : G → G →* Kˣ, Function.Injective χ₀ ∧ (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
    ∀ (τ : K →+* ℂ) (g₀ : Γ) (κ : (ZMod N)ˣ),
    τ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val →
    let χ := fun _ : α × β => χ₀
    let qG := fun _ : α × β => dualGrid label hi ho Q hf g₀ h κ
    let hqG := fun _ : α × β => dualGrid_bijective label hi ho Q hf g₀ h κ
    let M₀ := fun _ : α => shiftBasisMatrix h period t mark
    ∀ (S : AddSubgroup ((α → Fin d) → ZMod N)) (m J J₀ : ℕ) (D' : α → Matrix (Fin d) (Fin d) ℂ),
    (∀ a, D' a * M₀ a = 1) → 0 < (F₁ᶜ).card →
    ∀ (e : Fin k ≃ α × β × Fin d) (b : Fin k → ℤ)
      {Λ₀ : Type} [Fintype Λ₀] [DecidableEq Λ₀] (p : Λ₀ ≃ (Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))))
      (Z : α × β → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (r side bad : ℕ), bad * r ^ 8 ≤ Fintype.card G →
      4 * r^3 * Fintype.card (α × β) ≤ r^8 →
      side ≤ N → 2 * r^3 * (5 * ∑ i, (b i).natAbs) ≤ side →
    ∀ {H ε δ : ℝ}, 0 ≤ ε →
      (Fintype.card (α × β) : ℝ) * ε * (Real.exp H + ε)^(Fintype.card (α × β) - 1) ≤ δ →
      (∀ a : α × β, (∑ j, ‖(M₀ a.1 *ᵥ (fun i => -(b (e.symm (a.1,a.2,i)) : ℂ))) j‖) ≤ H) →
    let P : α × β → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ := fun a =>
      shiftedJet (jetIndices d J₀) (globalJetOrder (FullGrid (Fin n) N) d J₀) 1
        (fun x => physicalJet (N := N) h period t mark
          (fun j => -b (e.symm (a.1,a.2,j))) (fullGridPerm label hi ho Q hf g₀ x))
    let X := Λ₀ × (((RetainedBox F₁ m J) × (α × β → G)) × (α × β → JetIndex d J₀))
    let f := p.prodCongr (Equiv.refl (((RetainedBox F₁ m J) × (α × β → G)) × (α × β → JetIndex d J₀)))
    let U := (globalBlocksC (Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))) (multiJointC (RetainedBox F₁ m J)
      (fun a => simplexSampleU τ (χ a) J₀ (M₀ a.1) (qG a)))).submatrix f id

    (∀ a, ∃ L E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (Z a).map τ = P a + L + E ∧ L.rank ≤ bad * (jetIndices d J₀).card ∧ ∀ i j, ‖E i j‖ ≤ ε) →
    ∀ V₀ : Matrix ((RetainedBox F₁ m J) × (Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))) × (α × β → JetIndex d J₀ × G)) (Λ₀ × (((RetainedBox F₁ m J) × (α × β → G)) × (α × β → JetIndex d J₀))) ℂ, U * V₀ = 1 → V₀ * U = 1 →
    let I₂ := α × β → JetIndex d J₀ × G
    let C := Matrix.blockDiagonal (fun _ : (Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))) × I₂ =>
      retainedMatrix F₁ m J (subEnd (globalProper (α → β) (fun t : α × β => M₀ t.1))))
    let D₂ := Matrix.blockDiagonal (fun _ : (Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))) × I₂ =>
      retainedMatrix F₁ m J (subEnd (globalProper (α → β) (fun t : α × β => D' t.1))))
    let g := (Equiv.refl (RetainedBox F₁ m J)).prodCongr ((Equiv.refl (Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N))))).prodCongr (jetBoxEquiv qG hqG e J₀))
    let V := (U * C).submatrix id g
    let A := (D₂ * V₀).submatrix g id
    ∃ o : (α × β → JetIndex d J₀) → Fin k → ℤ, Function.Injective (boxPosition (N := N) o) ∧
      2 * r^3 * (5 * ∑ i, (b i).natAbs) ≤ side ∧
      ∃ L E : Matrix X X ℂ,
        (globalBlocks (fun _ : Λ₀ => globalShiftJointField (RetainedBox F₁ m J) Z)).map τ -
          V * registerShift (RetainedBox F₁ m J) (registerShift (Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))) (globalMatrix N o (-b) 1)) * A = L + E ∧
        2 * r^3 * L.rank ≤ Fintype.card X ∧ ∀ i j, ‖E i j‖ ≤ δ := by
  obtain ⟨χ₀,hinj,hχ,hphys⟩ := shiftFixedPhysical label hi ho Q hf h period t mark τ₀ ζ hζ h₀
  refine ⟨χ₀,hinj,hχ,?_⟩
  intro τ g₀ κ hτ χ qG hqG M₀ S m J J₀ D' hDM hd e b Λ₀ instF instD p Z r side bad
    hbad hr hs hb H ε δ hε hδ hw P X f U hZ V₀ hUV hVU
  refine subboxShift S m J τ J₀ χ qG hqG M₀ D' hDM hd e b p
    (fun _ => dualGrid_mul label hi ho Q hf g₀ h κ) (fun _ => hχ)
    Z r side bad hbad hr hs hb (Real.exp_pos H).le hε hδ
    (globalShiftIdeal_bound τ J₀ χ qG hqG (fun a => M₀ a.1) e b hw) ?_ V₀ ?_ ?_
  · intro a
    have he := hphys τ g₀ κ hτ (hqG a) J₀ e b a
    change globalShiftIdeal τ J₀ χ qG hqG (fun a => M₀ a.1) e b a = P a at he
    rw [he]
    exact hZ a
  · exact hUV.trans (globalShiftOne _ _)
  · exact hVU

end Q484.Smooth




