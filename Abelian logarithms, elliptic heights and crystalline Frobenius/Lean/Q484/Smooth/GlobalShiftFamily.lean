import Q484.Smooth.GlobalShiftPhysical
import Q484.Smooth.GlobalShiftDecay
import Q484.Smooth.GlobalShiftMagnitude
import Q484.Smooth.GlobalShiftBad
import Q484.Smooth.GlobalShiftPrecision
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

theorem globalShift_family (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    {Ξ : Type} (e : Fin k ≃ α × β × Fin d) (b : Ξ → Fin k → ℤ)
    (J₀ M bad side : ℕ) (x P B D : ℝ) (hx : 2 ≤ x) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hM : ∀ i j, ‖shiftBasisMatrix h period t mark i j‖ ≤ D)
    (hfq : ∀ l j, ‖(b l j : ℂ)‖ ≤ B)
    (hbad : bad * ⌊x⌋₊ ^ 40 ≤ 2 * Fintype.card G)
    (hr : Fintype.card (α × β) ≤ ⌈x⌉₊ ^ 2)
    (hs : side ≤ N) (hb : ∀ l, 2 * ⌈x⌉₊^3 * (5 * ∑ i, (b l i).natAbs) ≤ side)
    (hdecay : (2 * (d * (d * (B * D))) + 2) * (Fintype.card (α × β) : ℝ) + 3 * P ≤
      ((M / 4 : ℕ) : ℝ))
    (ψ : Γ → K →+* ℂ)
    (Z : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (hz : ∀ w σ, ∃ L E₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (Z w).map (ψ σ) = (show Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ from shiftedJet (jetIndices d J₀) (globalJetOrder (FullGrid (Fin n) N) d J₀) 1
        (fun y => physicalJet (N := N) h period t mark
          (fun j => -b w.1 (e.symm (w.2.1,w.2.2,j))) (fullGridPerm label hi ho Q hf σ y))) + L + E₀ ∧
      L.rank ≤ bad * (jetIndices d J₀).card ∧ ∀ i j, ‖E₀ i j‖ ≤ (1/2 : ℝ)^(M/4)) :
    ∃ χ₀ : G → G →* Kˣ, Function.Injective χ₀ ∧ (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
    ∀ (g₀ : Γ) (κ : (ZMod N)ˣ),
    ψ g₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val →
    let τ := ψ g₀
    let χ := fun _ : α × β => χ₀
    let qG := fun _ : α × β => dualGrid label hi ho Q hf g₀ h κ
    let hqG := fun _ : α × β => dualGrid_bijective label hi ho Q hf g₀ h κ
    let M₀ := fun _ : α => shiftBasisMatrix h period t mark
    ∀ (S : AddSubgroup ((α → Fin d) → ZMod N)) (m J : ℕ) (D' : α → Matrix (Fin d) (Fin d) ℂ),
    (∀ a, D' a * M₀ a = 1) → 0 < (F₁ᶜ).card →
    ∀ {Λ₀ : Type} [Fintype Λ₀] [DecidableEq Λ₀]
      (p : Λ₀ ≃ (Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N))))),
    let X := Λ₀ × (((RetainedBox F₁ m J) × (α × β → G)) × (α × β → JetIndex d J₀))
    let f := p.prodCongr (Equiv.refl (((RetainedBox F₁ m J) × (α × β → G)) × (α × β → JetIndex d J₀)))
    let U := (globalBlocksC (Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))) (multiJointC (RetainedBox F₁ m J)
      (fun a => simplexSampleU τ (χ a) J₀ (M₀ a.1) (qG a)))).submatrix f id

    ∀ V₀ : Matrix ((RetainedBox F₁ m J) × (Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))) × (α × β → JetIndex d J₀ × G)) (Λ₀ × (((RetainedBox F₁ m J) × (α × β → G)) × (α × β → JetIndex d J₀))) ℂ, U * V₀ = 1 → V₀ * U = 1 →
    let I₂ := α × β → JetIndex d J₀ × G
    let C := Matrix.blockDiagonal (fun _ : (Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))) × I₂ =>
      retainedMatrix F₁ m J (subEnd (globalProper (α → β) (fun t : α × β => M₀ t.1))))
    let D₂ := Matrix.blockDiagonal (fun _ : (Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))) × I₂ =>
      retainedMatrix F₁ m J (subEnd (globalProper (α → β) (fun t : α × β => D' t.1))))
    let g := (Equiv.refl (RetainedBox F₁ m J)).prodCongr ((Equiv.refl (Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N))))).prodCongr (jetBoxEquiv qG hqG e J₀))
    let V := (U * C).submatrix id g
    let A := (D₂ * V₀).submatrix g id
    ∀ l : Ξ, ∃ o : (α × β → JetIndex d J₀) → Fin k → ℤ, Function.Injective (boxPosition (N := N) o) ∧
      2 * ⌈x⌉₊^3 * (5 * ∑ i, (b l i).natAbs) ≤ side ∧
      ∃ L E : Matrix X X ℂ,
        (globalBlocks (fun _ : Λ₀ => globalShiftJointField (RetainedBox F₁ m J) (fun a => Z (l,a)))).map τ -
          V * registerShift (RetainedBox F₁ m J) (registerShift (Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))) (globalMatrix N o (-(b l)) 1)) * A = L + E ∧
        2 * ⌈x⌉₊^3 * L.rank ≤ Fintype.card X ∧ ∀ i j, ‖E i j‖ ≤ (2 : ℝ)^(-3 * P) := by
  obtain ⟨χ₀,hinj,hχ,hphys⟩ := globalShift_physical (α := α) (β := β) (k := k)
    label hi ho Q hf h period t mark τ₀ ζ hζ h₀
  refine ⟨χ₀,hinj,hχ,?_⟩
  intro g₀ κ hτ τ χ qG hqG M₀ S m J D' hDM hd Λ₀ instF instD p X f U V₀ hUV hVU
    I₂ C D₂ g V' A l
  have hx' : 2 ≤ ⌈x⌉₊ := by
    exact_mod_cast (hx.trans (Nat.le_ceil x))
  refine hphys τ g₀ κ hτ S m J J₀ D' hDM hd e (b l) p (fun a => Z (l,a))
    ⌈x⌉₊ side bad (globalShift_bad_budget hx hbad) (globalShift_register_budget hx' hr)
    hs (hb l) (ε := (1/2 : ℝ)^(M/4)) (by positivity)
    (globalShiftDecay _ M (d * (d * (B * D))) P (by positivity) hdecay) ?_
    (fun a => hz (l,a) g₀) V₀ hUV hVU
  intro a
  simpa only [Int.cast_neg] using globalShiftMatrixMagnitude (shiftBasisMatrix h period t mark)
    (fun j => -b l (e.symm (a.1,a.2,j))) hB
    (fun j => by rw [Int.cast_neg, norm_neg]; exact hfq l _) hM

end Q484.Smooth


