import Q484.Smooth.GlobalShiftLetters
import Q484.Upper.LetterBlocks
import Q484.Upper.LatticeDirection
import Q484.Readout.ShiftStandard
import Q484.Readout.ShiftLabelEquiv
noncomputable section
namespace Q484.Upper
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 10000000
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
theorem towerLetters (m J : ℕ) (S₀ : AddSubgroup (((Fin k₁) → Letter (Fin n)) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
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
    ∀ g₀ : Γ, ∃ κ : (ZMod N)ˣ, ψ g₀ ζ = ZMod.stdAddChar κ.val ∧
    let a := (globalOrdered label hi ho Q hf k₁ g₀).toAddEquiv.toAddMonoidHom
    let g := shiftGridMatrix label hi ho Q hf g₀ h
    ∃ p : Subtype P₀ ≃ Subtype (allowedLabels β ((S₀.map a).map e₀ : Set _)),
    (∀ l, (p l).val = globalRelabel κ g l.val) ∧
    let τ := ψ g₀
    let qG := fun _ : (Fin k₁) × β => dualGrid label hi ho Q hf g₀ h κ
    let hqG := fun _ : (Fin k₁) × β => dualGrid_bijective label hi ho Q hf g₀ h κ
    let M₀ := fun _ : (Fin k₁) => shiftBasisMatrix h period t mark
    let B₂ := Real.exp (d * (d * (B * D)))
    let ε₂ := (1/2 : ℝ)^(M / 4)
    let R := ⌈x⌉₊
    (∀ r a j, ∑ i, qG r a i * g i j = κ.val * Q₀ r a j) ∧
    (∀ r a c, qG r (a*c) = qG r a + qG r c) ∧
    bad * R^8 ≤ Fintype.card G ∧
    4 * R^3 * Fintype.card ((Fin k₁) × β) ≤ R^8 ∧
    0 ≤ B₂ ∧ 0 ≤ ε₂ ∧
    (Fintype.card ((Fin k₁) × β) : ℝ) * ε₂ * (B₂ + ε₂)^(Fintype.card ((Fin k₁) × β) - 1) ≤
      (2 : ℝ)^(-3 * P) ∧
    (∀ l, admissible l → ∀ f, letter l = Sum.inl f →
      let P' := globalShiftIdeal τ J₀ χ qG hqG (fun t => M₀ t.1) e f
      2 * R^3 * (5 * ∑ i, (f i).natAbs) ≤ side ∧ (∀ a i j, ‖P' a i j‖ ≤ B₂) ∧
      ∃ Z₀ : (Fin k₁) × β → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K,
        A l = globalBlocks (fun _ : Subtype P₀ => globalShiftJointField (RetainedBox F₁ m J) Z₀) ∧
        ∀ a, ∃ L E₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
          (Z₀ a).map τ = P' a + L + E₀ ∧ L.rank ≤ bad * (jetIndices d J₀).card ∧
          ∀ i j, ‖E₀ i j‖ ≤ ε₂) ∧
    (∀ l, admissible l → ∀ mask, letter l = Sum.inr mask →
      (s l = 1 ∨ s l = -1) ∧ A l = globalBlocks (fun x : Subtype P₀ =>
      globalJet F₁ m J J₀ (fun i j => (s l : K) * w i j) χ (ζ ^ s l) Q₀ x.val)) := by
  obtain ⟨χ₀,hinj,hχ,hphys⟩ := globalShift_letters label hi ho Q hf h period t mark
    τ₀ ζ hζ h₀ e b J₀ M bad side x P B D hx hB hD hM hfq hbad hr hb hdecay ψ Z hz
  obtain ⟨w,hw,hden,hall⟩ := latticeDirection (K := K) β k₁ h
  refine ⟨χ₀,hinj,hχ,w,hw,hden,hall,?_⟩
  intro e₀ P₀ χ Q₀ A g₀
  obtain ⟨κ,hζ',he⟩ := shiftStandardUnit τ₀ ζ hζ h₀ (ψ g₀)
  refine ⟨κ,hζ',?_⟩
  intro a g
  obtain ⟨p,hp⟩ := shiftLabelEquiv β label hi ho Q hf g₀ h κ S₀
  refine ⟨p,hp,?_⟩
  intro τ qG hqG M₀ B₂ ε₂ R
  obtain ⟨hb₀,hr₀,hB₂,hε₂,hδ₂,left⟩ := hphys g₀ κ he
  refine ⟨fun _ => dualGrid_matrix label hi ho Q hf g₀ h κ,
    fun _ => dualGrid_mul label hi ho Q hf g₀ h κ,hb₀,hr₀,hB₂,hε₂,hδ₂,?_,?_⟩
  · exact left letter admissible A (fun l hl f heq => ⟨hleft l hl f heq,
      letterBlocks_left P₀ F₁ m J J₀ letter s Z w χ ζ Q₀ l f heq⟩)
  · exact fun l hl mask heq => ⟨hright l hl mask heq,
      letterBlocks_right P₀ F₁ m J J₀ letter s Z w χ ζ Q₀ l mask heq⟩

end Q484.Upper
