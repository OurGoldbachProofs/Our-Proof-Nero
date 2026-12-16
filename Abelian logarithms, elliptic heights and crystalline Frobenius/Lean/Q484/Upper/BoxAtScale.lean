import Q484.Upper.BoxConjugates
import Q484.Upper.TowerAlphabet
import Q484.Smooth.FourierRowBound
open Q484.FourierCut
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.Upper
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {T β K : Type} [Field K] [NumberField K] {k₁ : ℕ}
    [Fintype β] [DecidableEq β]
    {N k n : ℕ} [NeZero N]

    {Γ E V : Type} [Group Γ] [AddCommGroup E] [DistribMulAction Γ E]
    [AddCommGroup V] [Module ℂ V]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : Γ, g • (N • Q) = N • Q)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
local notation "d" => (Fintype.card (Fin 1 × Letter (Fin n)))
local notation "G" => Multiplicative (FullGrid (Fin n) N)

local notation "P₁" => ↥((fullSelectionIndices (Fin k₁) (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin k₁) → β))
local notation "S₁" => allSelections (Fin k₁) (β × Fin d)
local notation "ι₀" => (Fin k₁ → Letter (Fin n))
local notation "M₁" => shiftBasisMatrix (flattenShift n) period t mark
local notation "Ξ" => (T × ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)))
theorem boxAtScale (m J : ℕ) (S₀ : AddSubgroup (((Fin k₁) → Letter (Fin n)) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin k₁) × β × Fin d) (slot : T → Fin k₁ ↪ Fin k)
    (J₀ side : ℕ) (x P Wmax : ℝ) (ψ : Γ → K →+* ℂ)
    (Z : Ξ × ((Fin k₁) × β) → Matrix (JetIndex d J₀ × FullGrid (Fin n) N)
      (JetIndex d J₀ × FullGrid (Fin n) N) K)
    (L H b : ℕ)
    (budget :
      let t₀ := Fintype.card (Fin k₁ × β)
      let mass := (2*(m:ℝ)^2+1)^d*(2:ℝ)^H
      2 ≤ x ∧ 4*⌈x⌉₊^3*t₀ ≤ ⌈x⌉₊^8 ∧ 0 < side ∧ side ≤ N ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin k₁ × β × Fin d) → 4*⌈x⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ m^2 → mass^t₀ ≤ Wmax ∧
        (t₀:ℝ)*(1/2:ℝ)^b*(mass*(1+fourierRowBound (symbolDirections M₁)*L)^J₀+
          (1/2:ℝ)^b)^(t₀-1) ≤ (2:ℝ)^(-3*P)))
    (hL : L ≤ m ^ 2)
    (bad chart : Finset (FullGrid (Fin n) N)) (keep : FullGrid (Fin n) N → Prop)
    (hbad : bad.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N))
    (hc : chart.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N))
    (hk : ∀ y ∉ chart, keep y)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N y)) Ωᶜ)
    {σ : Type} (z : (Fin d → ℂ) → σ → ℂ)
    (hz : ∀ g₀ : Γ, let perm := fullGridPerm label hi ho Q hf g₀
      ∀ l : Ξ × (Fin k₁ × β),
      ∃ (p : MvPolynomial σ K) (coeff : FullGrid (Fin n) N → (Fin d → ℕ) → K),
        Z l = shiftedJet (jetIndices d J₀) (globalJetOrder (FullGrid (Fin n) N) d J₀) 1 coeff ∧
        retainedJets Ω η L H b J₀ (symbolDirections M₁) (conjugatePolynomial (ψ g₀) p z) ∧
        ∀ y : FullGrid (Fin n) N, keep y →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N (perm y))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          ψ g₀ (coeff y i) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial (ψ g₀) p z)
              (fun j => (Q484.FourierCut.gridPoint (flattenOne n N (perm y)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) :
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
    BoxFiber (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (targetWord k₁ (flattenShift n)) Sg towerSign P₀ (ψ g₀) A (fun l => boundedLetter m l.2) M₀ direction side R tol Wmax := by
  obtain ⟨hx,hr,hp,hs,hb,hbound,hbudget⟩ := budget
  obtain ⟨hm,hδ⟩ := hbudget hL
  obtain ⟨hK,hv⟩ := fourierRowBound_spec (symbolDirections M₁)
  refine boxConjugates label hi ho Q hf period t mark m J S₀ τ₀ ζ hζ h₀ e
    (towerLetter slot) (fun l => boundedLetter m l.2) towerSign (fun l _ _ _ => towerSign_eq l)
    J₀ side x P Wmax ψ Z L H b _ hx hr hp hs (hb e) hbound hK.le hm hδ hL hv
    bad chart keep hbad hc hk hpoint z ?_
  intro g₀ perm l _ _ _ a
  obtain ⟨p,coeff,he,hret,hderiv⟩ := hz g₀ (l,a)
  exact ⟨p,fun g => coeff g.toAdd,he,hret,hderiv⟩
end Q484.Upper


