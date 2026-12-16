import Q484.Upper.TowerLetters
import Q484.Upper.TowerFiber
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.Upper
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
    {d N k n : ℕ} [NeZero N]

    {Γ E V : Type} [Group Γ] [AddCommGroup E] [DistribMulAction Γ E]
    [AddCommGroup V] [Module ℂ V]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : Γ, g • (N • Q) = N • Q)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
local notation "G" => Multiplicative (FullGrid (Fin n) N)

local notation "P₁" => ↥((fullSelectionIndices (Fin k₁) (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin k₁) → β))
local notation "S₁" => allSelections (Fin k₁) (β × Fin d)
local notation "ι₀" => (Fin k₁ → Letter (Fin n))
theorem towerCoordinates (m J : ℕ) (S₀ : AddSubgroup (((Fin k₁) → Letter (Fin n)) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    {Ξ : Type} (e : Fin k ≃ (Fin k₁) × β × Fin d) (b : Ξ → Fin k → ℤ)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (admissible : Ξ → Prop)
    (s : Ξ → ℤ)
    (hleft : ∀ l, admissible l → ∀ f, letter l = Sum.inl f → b l = f)
    (hright : ∀ l, admissible l → ∀ mask, letter l = Sum.inr mask → s l = 1 ∨ s l = -1)
    (J₀ M bad side : ℕ) (x P B D : ℝ) (hx : 2 ≤ x) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hM : ∀ i j, ‖shiftBasisMatrix h period t mark i j‖ ≤ D)
    (hfq : ∀ l j, ‖(b l j : ℂ)‖ ≤ B)
    (hbad : bad * ⌊x⌋₊ ^ 40 ≤ 2 * Fintype.card G)
    (hr : Fintype.card ((Fin k₁) × β) ≤ ⌈x⌉₊ ^ 2)
    (hb : ∀ l, 2 * ⌈x⌉₊^3 * (5 * ∑ i, (b l i).natAbs) ≤ side)
    (hdecay : (2 * (d * (d * (B * D))) + 2) * (Fintype.card ((Fin k₁) × β) : ℝ) + 3 * P ≤
      ((M / 4 : ℕ) : ℝ))
    (ψ : Γ → K →+* ℂ)
    (Z : Ξ × ((Fin k₁) × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (hz : ∀ w σ, ∃ L E₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (Z w).map (ψ σ) = (show Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ from shiftedJet (jetIndices d J₀) (globalJetOrder (FullGrid (Fin n) N) d J₀) 1
        (fun y => physicalJet (N := N) h period t mark
          (fun j => -b w.1 (e.symm (w.2.1,w.2.2,j))) (fullGridPerm label hi ho Q hf σ y))) + L + E₀ ∧
      L.rank ≤ bad * (jetIndices d J₀).card ∧ ∀ i j, ‖E₀ i j‖ ≤ (1/2 : ℝ)^(M/4)) :
    ∃ χ₀ : G → G →* Kˣ, Function.Injective χ₀ ∧ (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
    ∃ w : ↥(allSelections (Fin k₁) (β × Fin d)) → P₁ ⊕ ((Fin k₁) → β) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin k₁) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k₁ (jetDirection (Fin n) ℂ ∘ targetLetter h))) c j) ∧
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) ∧
    let e₀ := (targetEquiv N (targetWord k₁ h)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin k₁) × β => χ₀
    let Q₀ := fun _ : (Fin k₁) × β => fun x : G => (shiftQ h N x).toAdd
    let A := letterBlocks P₀ F₁ m J J₀ letter s Z w χ ζ Q₀
    let M₀ := fun _ : Fin k₁ => shiftBasisMatrix h period t mark
    let direction := pureCoordinates k₁ (jetDirection (Fin n) ℂ ∘ targetLetter h)
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)
    ∀ g₀ : Γ,
    let Sg := S₀.map (globalOrdered label hi ho Q hf k₁ g₀).toAddEquiv.toAddMonoidHom
    TowerFiber (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (targetWord k₁ h) Sg s P₀ (ψ g₀) A admissible M₀ direction side R tol := by
  obtain ⟨χ₀,hinj,hχ,w,hwτ,hden,hall,model⟩ := towerLetters label hi ho Q hf h period t mark
    m J S₀ τ₀ ζ hζ h₀ e b letter admissible s hleft hright J₀ M bad side x P B D hx hB hD
    hM hfq hbad hr hb hdecay ψ Z hz
  refine ⟨χ₀,hinj,hχ,w,hwτ,hden,hall,?_⟩
  intro e₀ P₀ χ Q₀ A M₀ direction R tol g₀ Sg
  obtain ⟨κ,hζ',p,hp,hQ,hqmul,hbad',hrank,hB₂,hε₂,hδ₂,left,right⟩ := model g₀
  exact towerFiber_of_letters (J₀ := J₀) (m := m) (J := J) («G» := G) (k := k)
    (targetWord k₁ h) Sg s P₀ (ψ g₀) A letter admissible M₀ direction e side R tol
    (fun _ => dualGrid label hi ho Q hf g₀ h κ) (fun _ => dualGrid_bijective label hi ho Q hf g₀ h κ)
    χ (fun _ => hinj) p κ (shiftGridMatrix label hi ho Q hf g₀ h) hp ζ hζ' Q₀ hQ hqmul (fun _ => hχ)
    w (hwτ (ψ g₀)) 1 hden zero_le_one hall bad hbad' hrank hB₂ hε₂ hδ₂ left right
end Q484.Upper
