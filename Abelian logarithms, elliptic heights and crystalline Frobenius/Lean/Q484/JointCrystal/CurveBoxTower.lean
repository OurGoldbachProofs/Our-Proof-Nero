import Q484.JointCrystal.CurveBoxBasis
import Q484.JointCrystal.CurveBoxDual
import Q484.JointCrystal.CurveBoxLabel
import Q484.JointCrystal.CurveBoxDirection
import Q484.Upper.TowerLetters
import Q484.Upper.BoxFiber
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.JointCrystal
open Q484.Upper Q484.Height Q484.Crystal
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {β K : Type} [Field K] [NumberField K] {k₁ : ℕ}
    [Fintype β] [DecidableEq β]
    {d N k : ℕ} [NeZero N]

    {Γ I : Type} [Group Γ] [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
    (h : Fin d ≃ Col I (PairIndex I))
    (ρ : Γ →* CoordinateAut (Col I (PairIndex I)) N)
    (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (mark : MarkIndex I (PairIndex I) → ℂ) (c : Cross I (PairIndex I) ℂ)
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "P₁" => ↥((fullSelectionIndices (Fin k₁) (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin k₁) → β))
local notation "S₁" => allSelections (Fin k₁) (β × Fin d)
local notation "ι₀" => (Fin k₁ → Col I (PairIndex I))
theorem curveBoxTower (m J : ℕ) (S₀ : AddSubgroup (((Fin k₁) → Col I (PairIndex I)) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    {Ξ : Type} (e : Fin k ≃ (Fin k₁) × β × Fin d)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (admissible : Ξ → Prop)
    (s : Ξ → ℤ)
    (hright : ∀ l, admissible l → ∀ mask, letter l = Sum.inr mask → s l = 1 ∨ s l = -1)
    (J₀ side : ℕ) (x P Wmax : ℝ)
    (ψ : Γ → K →+* ℂ)
    (Z : Ξ × ((Fin k₁) × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K) :
    ∀ χ₀ : G → G →* Kˣ, Function.Injective χ₀ → (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) →
    ∃ w : ↥(allSelections (Fin k₁) (β × Fin d)) → P₁ ⊕ ((Fin k₁) → β) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin k₁) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k₁ (jetDirection I (PairIndex I) ℂ ∘ h))) c j) ∧
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) ∧
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin k₁)) h)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin k₁) × β => χ₀
    let Q₀ := fun _ : (Fin k₁) × β => fun x : G => x.toAdd
    let A := letterBlocks P₀ F₁ m J J₀ letter s Z w χ ζ Q₀
    let M₀ := fun _ : Fin k₁ => curveBoxBasis h U B mark c
    let direction := pureCoordinates k₁ (jetDirection I (PairIndex I) ℂ ∘ h)
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)
    ∀ g₀ : Γ,
    let Sg := S₀.map (wordRepresentation k₁ ρ g₀).toAddEquiv.toAddMonoidHom
    ∃ κ : (ZMod N)ˣ, ψ g₀ ζ = ZMod.stdAddChar κ.val ∧
    ψ g₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val ∧
    ∃ p : Subtype P₀ ≃ Subtype (allowedLabels β (Sg.map e₀ : Set _)),
      (∀ l, (p l).val = globalRelabel κ ((curveBoxMatrix h ρ g₀).val) l.val) ∧
    ((∀ D' : Fin k₁ → Matrix (Fin d) (Fin d) ℂ, (∀ r, D' r * M₀ r = 1) →
      BoxAction (m := m) (J := J) (J₀ := J₀) (Sg.map e₀) P₀ (ψ g₀) A letter admissible χ
        (fun _ => curveBoxDual (curveBoxMatrix h ρ g₀).val (curveBoxMatrix h ρ g₀).isUnit κ) (fun _ => curveBoxDual_bijective (curveBoxMatrix h ρ g₀).val (curveBoxMatrix h ρ g₀).isUnit κ)
        M₀ D' e p R side Wmax tol) →
    BoxFiber (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin k₁)) h) Sg s P₀ (ψ g₀) A admissible M₀ direction side R tol Wmax) := by
  intro χ₀ hinj hχ
  obtain ⟨w,hwτ,hden,hall⟩ := curveBoxDirection (K := K) β k₁ h
  refine ⟨w,hwτ,hden,hall,?_⟩
  intro e₀ P₀ χ Q₀ A M₀ direction R tol g₀ Sg
  obtain ⟨κ,hζ',he⟩ := shiftStandardUnit τ₀ ζ hζ h₀ (ψ g₀)
  obtain ⟨p,hp⟩ := curveBoxWordLabelEquiv β h ρ g₀ κ S₀
  refine ⟨κ,hζ',he,p,hp,?_⟩
  intro left
  exact boxFiber_of_letters (J₀ := J₀) (m := m) (J := J) («G» := G) (k := k)
    (Equiv.arrowCongr (Equiv.refl (Fin k₁)) h) Sg s P₀ (ψ g₀) A letter admissible M₀ direction e side R tol
    (fun _ => curveBoxDual (curveBoxMatrix h ρ g₀).val (curveBoxMatrix h ρ g₀).isUnit κ) (fun _ => curveBoxDual_bijective (curveBoxMatrix h ρ g₀).val (curveBoxMatrix h ρ g₀).isUnit κ)
    χ (fun _ => hinj) p κ ((curveBoxMatrix h ρ g₀).val) hp ζ hζ' Q₀
    (fun _ => curveBoxDual_matrix (curveBoxMatrix h ρ g₀).val (curveBoxMatrix h ρ g₀).isUnit κ)
    (fun _ => curveBoxDual_mul (curveBoxMatrix h ρ g₀).val (curveBoxMatrix h ρ g₀).isUnit κ) (fun _ => hχ)
    w (hwτ (ψ g₀)) 1 hden zero_le_one hall Wmax left
    (fun l hl mask heq => ⟨hright l hl mask heq,
      letterBlocks_right P₀ F₁ m J J₀ letter s Z w χ ζ Q₀ l mask heq⟩)
end Q484.JointCrystal


