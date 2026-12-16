import Q484.Upper.BoxAtStage
import Q484.Upper.BoxNumerics
import Q484.Readout.LevelRoot
open Q484.FourierCut
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.Main
open Q484.Upper
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192


variable {T β K : Type} [Field K] [NumberField K] {k₁ : ℕ}
    [Fintype β] [DecidableEq β]
    {N k n : ℕ} [NeZero N]

    {Γ E V : Type} [Group Γ] [AddCommGroup E] [DistribMulAction Γ E]
    [AddCommGroup V] [Module ℂ V]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : Γ, g • (N • Q) = N • Q)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)

/-- A common Fourier character and change of basis for every conjugate
of an actual algebraic matrix family, at a fixed level of the tower. -/
def registerBoxes (m J : ℕ) (S₀ : AddSubgroup ((Fin k₁ → Letter (Fin n)) → ZMod N))
    (τ₀ : K →+* ℂ) (ζ : K) (slot : T → Fin k₁ ↪ Fin k)
    (J₀ side : ℕ) (x P Wmax : ℝ) (ψ : Γ → K →+* ℂ)
    (Z : (T × ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁))) × (Fin k₁ × β) →
      Matrix (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) J₀ × FullGrid (Fin n) N)
        (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) J₀ × FullGrid (Fin n) N) K) : Prop :=
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let G := Multiplicative (FullGrid (Fin n) N)
    let P₁ := ↥((fullSelectionIndices (Fin k₁) (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (Fin k₁ → β)
    ∃ χ₀ : G → G →* Kˣ, Function.Injective χ₀ ∧ (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
    (∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (u : Fin d → ℤ) (y : G),
      τ₀ (globalShiftChar χ₀ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
        (fun j => (u j : ZMod N)) y : K) = Complex.exp (2 * Real.pi * Complex.I *
          (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
            (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N)) ∧
    ∃ w : ↥(allSelections (Fin k₁) (β × Fin d)) → P₁ ⊕ ((Fin k₁) → β) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin k₁) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k₁ (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n)))) c j) ∧
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) ∧
    let e₀ := (targetEquiv N (targetWord k₁ (flattenShift n))).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin k₁) × β => χ₀
    let Q₀ := fun _ : (Fin k₁) × β => fun x : G => (shiftQ (flattenShift n) N x).toAdd
    let A := letterBlocks («G» := G) P₀ F₁ m J J₀ (towerLetter slot) towerSign Z w χ ζ Q₀
    let M₀ := fun _ : Fin k₁ => shiftBasisMatrix (flattenShift n) period t mark
    let direction := pureCoordinates k₁ (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n))
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)
    ∀ g₀ : Γ,
    let Sg := S₀.map (globalOrdered label hi ho Q hf k₁ g₀).toAddEquiv.toAddMonoidHom
    BoxStageInput (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (targetWord k₁ (flattenShift n)) Sg P₀ (ψ g₀) M₀ direction side R tol A Wmax

theorem shift_register_bound (slot : T → Fin k₁ ↪ Fin k) (m : ℕ)
    (w : T × ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁))) (i : Fin k) :
    ‖(towerShift slot m w i : ℂ)‖ ≤ (m : ℝ) := by
  simpa using (Nat.cast_le (α := ℝ)).mpr (towerShift_bound slot m w i)
end Q484.Main
