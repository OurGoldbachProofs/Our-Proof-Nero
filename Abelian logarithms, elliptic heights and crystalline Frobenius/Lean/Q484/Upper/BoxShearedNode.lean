import Q484.Upper.BoxWideNodeConjugate
import Q484.FourierCut.NodePhase
import Q484.Upper.BoxNodePresented
import Q484.Upper.BoxWideNodeTower
import Q484.Upper.BoxTower
import Q484.Readout.ShiftFixedBoth
import Q484.Upper.BoxUnion
import Q484.Upper.BoxPresented
open Q484.FourierCut Q484.General
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.Upper
variable {Pwide : ℝ}
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {β K : Type} [Field K] [NumberField K] {k₁ : ℕ}
    [Fintype β] [DecidableEq β]
    {N k n : ℕ} [NeZero N]

    {Γ E V : Type} [Group Γ] [AddCommGroup E] [DistribMulAction Γ E]
    [AddCommGroup V] [Module ℂ V]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (shift : Fin n → ZMod N)

local notation "d" => (Fintype.card (Fin 1 × Letter (Fin n)))
local notation "G" => Multiplicative (FullGrid (Fin n) N)

local notation "P₁" => ↥((fullSelectionIndices (Fin k₁) (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin k₁) → β))
local notation "S₁" => allSelections (Fin k₁) (β × Fin d)
local notation "ι₀" => (Fin k₁ → Letter (Fin n))
theorem boxShearedNode (M : Matrix (Fin d) (Fin d) ℂ) (m J : ℕ) (S₀ : AddSubgroup (((Fin k₁) → Letter (Fin n)) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    {Ξ : Type} (e : Fin k ≃ (Fin k₁) × β × Fin d)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (admissible : Ξ → Prop)
    (s : Ξ → ℤ)
    (hright : ∀ l, admissible l → ∀ mask, letter l = Sum.inr mask → s l = 1 ∨ s l = -1)
    (J₀ side : ℕ) (x P Wmax : ℝ)
    (τ : K →+* ℂ) (g₀ : Γ)
    (Z : Ξ × ((Fin k₁) × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (χ₀ : G → G →* Kˣ) (hinj : Function.Injective χ₀) (hχ : ∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b)
    (hpair : ∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (u : Fin d → ℤ) (y : G),
      τ₀ (globalShiftChar χ₀ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
        (fun j => (u j : ZMod N)) y : K) = Complex.exp (2 * Real.pi * Complex.I *
          (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
            (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N))
    (w : ↥(allSelections (Fin k₁) (β × Fin d)) → P₁ ⊕ ((Fin k₁) → β) → K)
    (hwτ : ∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin k₁) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k₁ (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n)))) c j)
    (hden : ∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1)
    (L H b : ℕ) (K₁ : ℝ)
    (hx : 2 ≤ x) (hr : 4 * ⌈x⌉₊^3 * Fintype.card (Fin k₁ × β) ≤ ⌈x⌉₊^8)
    (hp : 0 < side) (hs : side ≤ N) (hb : 4 * ⌈x⌉₊^3 * (4*k*L) ≤ side)
    (hbound : 0 ≤ Wmax) (hK : 0 ≤ K₁)
    (hm : ((2 * (m : ℝ)^2 + 1)^d * 2^H) ^ Fintype.card (Fin k₁ × β) ≤ Wmax)
    (hδ : (Fintype.card (Fin k₁ × β) : ℝ) * (1/2:ℝ)^b *
      (((2 * (m : ℝ)^2 + 1)^d * 2^H) * (1 + K₁ * L)^J₀ +
        (1/2:ℝ)^b)^(Fintype.card (Fin k₁ × β) - 1) ≤ (2:ℝ)^(-3*P))
    (hL : L ≤ m ^ 2) (hv : ∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ K₁)
    (bad : Finset (FullGrid (Fin n) N))
    (hc : bad.card * ⌊x⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N))
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ g ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N g)) Ωᶜ)
    (hz : ∀ l, admissible l → ∀ f, letter l = Sum.inl f → ∀ a : Fin k₁ × β,
      ∃ (p : (Fin d → ℂ) → ℂ) (coeff : G → (Fin d → ℕ) → K),
        Z (l,a) = shiftedJet (jetIndices d J₀) (globalJetOrder G d J₀) 1 coeff ∧
        retainedJets Ω η L H b J₀ (symbolDirections M) p ∧
        ∀ g : G, fullGridPerm label hi ho 0 (fun _ : Γ => by simp) g₀ g.toAdd ∉ bad → ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          τ (coeff g i) = holoMultiDeriv (symbolDirections M) i p
            (fun j => (Q484.FourierCut.gridPoint (flattenOne n N (fullGridPerm label hi ho 0 (fun _ : Γ => by simp) g₀ g.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) :
    let e₀ := (targetEquiv N (targetWord k₁ (flattenShift n))).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin k₁) × β => dualCharacter χ₀ (markMulEquiv shift)
    let Q₀ := fun _ : (Fin k₁) × β => fun x : G => (shiftQ (flattenShift n) N x).toAdd
    let A := letterBlocks P₀ F₁ m J J₀ letter s Z w χ ζ Q₀
    let M₀ := fun _ : Fin k₁ => M
    let direction := pureCoordinates k₁ (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n))
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)

    let Sg := S₀.map (globalOrdered (nodeLabel label) (nodeLabel_inj label hi) (nodeLabel_onto label ho) (0,1) (nodeFixed E N) k₁ (nodeAction label g₀ shift)).toAddEquiv.toAddMonoidHom
    BoxWideFiber (Pwide := Pwide) (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (targetWord k₁ (flattenShift n)) Sg s P₀ τ A admissible M₀ direction side R tol Wmax := by
  intro e₀ P₀ χ Q₀ A M₀ direction R tol Sg
  obtain ⟨hi',hm'⟩ := dualCharacter_spec χ₀ (markMulEquiv shift) hinj hχ
  exact boxWideNodeConjugate (Pwide := Pwide) (nodeLabel label)
    (nodeLabel_inj label hi) (nodeLabel_onto label ho) (0,1) (nodeFixed E N) M
    m J S₀ τ₀ ζ hζ h₀ e letter admissible s hright J₀ side x P Wmax τ
    (nodeAction label g₀ shift) Z (dualCharacter χ₀ (markMulEquiv shift)) hi' hm'
    w hwτ hden hall L H b K₁ hx hr hp hs hb hbound hK hm hδ hL hv
    (fullGridPerm label hi ho 0 (fun _ : Γ => by simp) g₀) bad hc
    (fun κ hκ => nodePhase label hi ho τ₀ ζ hζ h₀ χ₀ hpair τ g₀ κ hκ shift
      (dualGrid_bijective (nodeLabel label) (nodeLabel_inj label hi) (nodeLabel_onto label ho)
        (0,1) (nodeFixed E N) (nodeAction label g₀ shift) (flattenShift n) κ))
    hpoint hz
end Q484.Upper

