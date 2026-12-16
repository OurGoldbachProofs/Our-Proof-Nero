import Q484.Upper.BoxNaturalStage
import Q484.Upper.BoxMovingStage
import Q484.Criterion.DiscNodeDirection
import Q484.Readout.NodeCenters
import Q484.Readout.NodeInput
import Q484.Upper.BoxMovingNode
import Q484.Upper.BoxSharpStageInput
import Q484.FourierCut.NodePhase
import Q484.Upper.BoxNodePresented
import Q484.Upper.BoxMovingTower
import Q484.Upper.BoxTower
import Q484.Readout.ShiftFixedBoth
import Q484.Upper.BoxUnion
import Q484.Upper.BoxPresented
open Q484.FourierCut Q484.General
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.Upper
variable {T : Type}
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
local notation "Ξ" => (T × ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)))
theorem boxNaturalWitness [Nonempty β] (M : Matrix (Fin d) (Fin d) ℂ) (m J : ℕ) (S₀ : AddSubgroup (((Fin k₁) → Letter (Fin n)) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin k₁) × β × Fin d)
    (slot : T → Fin k₁ ↪ Fin k)
    (J₀ side : ℕ) (x P Wmax power : ℝ)
    (τ : K →+* ℂ) (g₀ : ((Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N)))
    (raw : Ξ × ((Fin k₁) × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (Fin n) K))
    (χ₀ : G → G →* Kˣ) (hinj : Function.Injective χ₀) (hχ : ∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b)
    (hpair : ∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (u : Fin d → ℤ) (y : G),
      τ₀ (globalShiftChar χ₀ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
        (fun j => (u j : ZMod N)) y : K) = Complex.exp (2 * Real.pi * Complex.I *
          (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
            (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N))
    (anchor : Fin n → ℤ) (poly : MvPolynomial (Fin n) ℚ)
    {size : ℕ} (node : Fin n → Fin size)
    (L H b : ℕ) (K₁ : ℝ)
    (hx : 2 ≤ x) (hr : 4 * ⌈x⌉₊^3 * Fintype.card (Fin k₁ × β) ≤ ⌈x⌉₊^8)
    (hp : 0 < side) (hs : side ≤ N) (hb : 4 * ⌈x⌉₊^3 * (4*k*L) ≤ side)
    (hbound : 0 ≤ Wmax) (hK : 0 ≤ K₁)
    (hm : ((2 * (m : ℝ)^2 + 1)^d * 2^H) ^ Fintype.card (Fin k₁ × β) ≤ Wmax)
    (hδ : (Fintype.card (Fin k₁ × β) : ℝ) * (1/2:ℝ)^b *
      (((2 * (m : ℝ)^2 + 1)^d * 2^H) * (1 + K₁ * L)^J₀ +
        (1/2:ℝ)^b)^(Fintype.card (Fin k₁ × β) - 1) ≤ (2:ℝ)^(-3*P*x^power))
    (hL : L ≤ m ^ 2) (hv : ∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ K₁)
    (bad : Finset (FullGrid (Fin n) N))
    (hc : bad.card * ⌊x⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N))
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ g ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N g)) Ωᶜ)
    (hz : ∀ l : Ξ, boundedLetter m l.2 → ∀ f, towerLetter slot l = Sum.inl f → ∀ a : Fin k₁ × β,
      ∃ (p : (Fin d → ℂ) → ℂ) (coeff : G → (Fin d → ℕ) → K),
        (raw (l,a)).map (MvPolynomial.eval (fun i => ((node i).val : K))) = shiftedJet (jetIndices d J₀) (globalJetOrder G d J₀) 1 coeff ∧
        retainedJets Ω η L H b J₀ (symbolDirections M) p ∧
        ∀ g : G, nodeCenterPerm g₀.toEquiv g.toAdd ∉ bad → ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          τ (coeff g i) = holoMultiDeriv (symbolDirections M) i p
            (fun j => (Q484.FourierCut.gridPoint (flattenOne n N (nodeCenterPerm g₀.toEquiv g.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) :
    ∀ {w₀ count : ℕ} (A' : Matrix ι₀ (Fin w₀) ℤ) (enum : Fin count ≃ ι₀)
      (D : ℕ) (a z₀ : ℝ) (c : ℕ),
    let dir := nodeDirection (flattenShift n) k₁ poly anchor (Q484.Criterion.gridPoint anchor (some node))
    let r₀ := targetWord k₁ (flattenShift n)
    (∀ g, ‖dir g‖ ≤ (m:ℝ)^c) → M⁻¹ * M = 1 →
    (∀ i j, ‖M i j‖ ≤ (m:ℝ)^c) → (∀ i j, ‖M⁻¹ i j‖ ≤ (m:ℝ)^c) →
    (∃ u : Fin w₀ → ℂ, (∀ t, ‖u t‖ ≤ (2:ℝ)^(m^2)) ∧
      ∀ g, ‖globalFullTransform (fun _ : Fin k₁ => M) dir g - ∑ t, (A' (r₀ g) t : ℂ)*u t‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
    Wmax ≤ 2^(P*x^(10*z₀)) →
    (∀ g : CoordinateAut ι₀ N, let Y := S₀.map g.toAddEquiv.toAddMonoidHom
       Y.index = m ∧ FrequencyBudget Y (ColumnMap N A').range D ∧ D ≤ (Y ⊔ (ColumnMap N A').range).index) →
    (∀ idx : ℕ, D ≤ idx → (D:ℝ)^((1/2:ℝ)+2*a*k₁*(w₀:ℝ)) *
       (∏ t, ‖fun j => A' (enum j) t‖) ≤ (idx:ℝ)) →
    let label₀ := AddMonoidHom.id (Fin n → ZMod N)
    let ho₀ : ∀ y, N • y = 0 → ∃ v, label₀ v = y := fun y _ => ⟨y,rfl⟩
    let z := fun i => ((node i).val : K)
    let Z := fun l => (raw l).map (MvPolynomial.eval z)
    let w := (movingDirection β (jetCoefficients K k₁ anchor poly ∘ targetWord k₁ (flattenShift n))).map (MvPolynomial.eval z)
    let direction₀ := nodeDirection (flattenShift n) k₁ poly anchor (Q484.Criterion.gridPoint anchor (some node))
    let e₀ := (targetEquiv N (targetWord k₁ (flattenShift n))).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin k₁) × β => dualCharacter χ₀ (markMulEquiv shift)
    let Q₀ := fun _ : (Fin k₁) × β => fun x : G => (shiftQ (flattenShift n) N x).toAdd
    let A := letterBlocks P₀ F₁ m J J₀ (towerLetter slot) towerSign Z w χ ζ Q₀
    let M₀ := fun _ : Fin k₁ => M
    let direction := direction₀
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P*x^power)

    ∃ (Sg : AddSubgroup (ι₀ → ZMod N)) (B L : Fin k₁ → Matrix (Fin d) (Fin d) ℂ)
      (direction : (Fin k₁ → Fin d) → ℂ) (u : Fin w₀ → ℂ) (W : ℝ) (index : ℕ),
      (∀ g, ‖direction g‖ ≤ (m:ℝ)^c) ∧
      (∀ t, L t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (m:ℝ)^c) ∧
      (∀ t i j, ‖L t i j‖ ≤ (m:ℝ)^c) ∧ (∀ t, ‖u t‖ ≤ (2:ℝ)^(m^2)) ∧
      (∀ g, ‖globalFullTransform B direction g - ∑ t, (A' (r₀ g) t : ℂ)*u t‖ ≤ ((2:ℝ)^(m^4))⁻¹) ∧
      W ≤ 2^(P*x^(10*z₀)) ∧
      BoxSharpStageInput (sharpδ := (2:ℝ)^(-4*P*x^power)) (Pwide := P) (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
        r₀ Sg P₀ τ B direction side R tol A W ∧
      Sg.index = m ∧ FrequencyBudget Sg (ColumnMap N A').range index ∧
      (D:ℝ)^((1/2:ℝ)+2*a*k₁*(w₀:ℝ)) * (∏ t, ‖fun j => A' (enum j) t‖) ≤
        ((Sg ⊔ (ColumnMap N A').range).index : ℝ) := by
  intro w₀ count A' enum D a z₀ c dir r₀ hdir hiM hM hI approx hW good prod
  intro label₀ ho₀ z Z w direction₀ e₀ P₀ χ Q₀ A M₀ direction R tol
  obtain ⟨u,hu,ht⟩ := approx
  let g := globalOrdered (nodeLabel label₀) (nodeLabel_inj label₀ Function.injective_id)
    (nodeLabel_onto label₀ ho₀) (0,1) (nodeFixed (Fin n → ZMod N) N) k₁ (nodeAction label₀ g₀ shift)
  have hg := good g
  refine ⟨S₀.map g.toAddEquiv.toAddMonoidHom, M₀, fun _ => M⁻¹, dir, u, Wmax, D, hdir,
    fun _ => hiM, fun _ => hM, fun _ => hI, hu, ht, hW, ?_, hg.1, hg.2.1, prod _ hg.2.2⟩
  exact boxNaturalStage shift M m J S₀ τ₀ ζ hζ h₀ e slot J₀ side x P Wmax power τ g₀ raw χ₀
    hinj hχ hpair anchor poly node L H b K₁ hx hr hp hs hb hbound hK hm hδ hL hv bad hc hpoint hz
end Q484.Upper
