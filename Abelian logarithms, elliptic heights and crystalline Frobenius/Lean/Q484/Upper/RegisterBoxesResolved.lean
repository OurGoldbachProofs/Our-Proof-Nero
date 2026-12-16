import Q484.Main.RegisterBoxes
import Q484.Upper.BoxResolution
open Q484.FourierCut
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.Upper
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


theorem registerBoxesResolved [Nonempty β] (m J : ℕ) (S₀ : AddSubgroup ((Fin k₁ → Letter (Fin n)) → ZMod N))
    (τ₀ : K →+* ℂ) (ζ : K) (slot : T → Fin k₁ ↪ Fin k)
    (J₀ side : ℕ) (x P Wmax : ℝ) (ψ : Γ → K →+* ℂ)
    (Z : (T × ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁))) × (Fin k₁ × β) →
      Matrix (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) J₀ × FullGrid (Fin n) N)
        (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) J₀ × FullGrid (Fin n) N) K)
    (raw : registerBoxes label hi ho Q hf period t mark m J S₀ τ₀ ζ slot J₀ side x P Wmax ψ Z)
    (t₀ : T) (hN : N = m^k₁) :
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

    ∀ {n₀ n' D₁ : ℕ} (A' : Matrix (Fin k₁ → Letter (Fin n)) (Fin n₀) ℤ)
      (B' : Matrix (Fin n₀) (Fin k₁ → Letter (Fin n)) ℤ)
      (enum : Fin n' ≃ (Fin k₁ → Letter (Fin n))) {b : ℕ},
    B' * A' = 1 → Sg.index = m → FrequencyBudget Sg (ColumnMap N A').range b → 0 < n₀ →
    ∀ a₀ C₁ z R₀ H : ℝ,
    GridTargets m D₁ a₀ (targetWord k₁ (flattenShift n)) (globalFullTransform M₀ direction) A' enum →
    ∀ {b₁ H₁ v a : ℝ},
    TowerEnvelope β N m J J₀ side R
      (Fintype.card (Subtype P₀ × ((RetainedBox F₁ m J × (Fin k₁ × β → G)) ×
        (Fin k₁ × β → JetIndex d J₀)))) D₁ R₀ z a₀ C₁ H ((2:ℝ)^(-4*precision a₀ m D₁))
      tol b₁ H₁ v a M₀ (fun _ => (shiftBasisMatrix (flattenShift n) period t mark)⁻¹) direction →
    Wmax ≤ 2^((m:ℝ)*R₀^z) →
    BoxResolution (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      Sg P₀ (ψ g₀) tol A A' enum D₁ a₀ C₁ z R₀ := by
  obtain ⟨χ₀,hinj,hχ,hmain,w,hw,hden,hall,model⟩ := raw
  refine ⟨χ₀,hinj,hχ,hmain,w,hw,hden,hall,?_⟩
  intro e₀ P₀ χ Q₀ A M₀ direction R tol g₀ Sg n₀ n' D₁ A' B' enum b hsplit hi' hf' hw'
  intro a₀ C₁ z R₀ H targets b₁ H₁ v a env hW
  exact model g₀ t₀ A' B' enum hsplit hi' hf' hw' hN
    (fun _ => (shiftBasisMatrix (flattenShift n) period t mark)⁻¹)
    (fun _ => Matrix.nonsing_inv_mul _ (shiftBasisMatrix_unit _ period t mark))
    a₀ C₁ z R₀ H targets env hW

end Q484.Upper

