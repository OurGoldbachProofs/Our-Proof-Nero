import Q484.Upper.BoxNodePresented
import Q484.Upper.BoxWideNodeTower
import Q484.Upper.BoxTower
import Q484.Readout.ShiftFixedBoth
import Q484.Upper.BoxUnion
import Q484.Upper.BoxPresented
open Q484.FourierCut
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
    (Q : E) (hf : ∀ g : Γ, g • (N • Q) = N • Q)

local notation "d" => (Fintype.card (Fin 1 × Letter (Fin n)))
local notation "G" => Multiplicative (FullGrid (Fin n) N)

local notation "P₁" => ↥((fullSelectionIndices (Fin k₁) (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin k₁) → β))
local notation "S₁" => allSelections (Fin k₁) (β × Fin d)
local notation "ι₀" => (Fin k₁ → Letter (Fin n))
theorem boxWideNodeConjugate (M : Matrix (Fin d) (Fin d) ℂ) (m J : ℕ) (S₀ : AddSubgroup (((Fin k₁) → Letter (Fin n)) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    {Ξ : Type} (e : Fin k ≃ (Fin k₁) × β × Fin d)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (admissible : Ξ → Prop)
    (s : Ξ → ℤ)
    (hright : ∀ l, admissible l → ∀ mask, letter l = Sum.inr mask → s l = 1 ∨ s l = -1)
    (J₀ side : ℕ) (x P Wmax : ℝ)
    (τ : K →+* ℂ) (g₀ : Γ)
    (Z : Ξ × ((Fin k₁) × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (χ₀ : G → G →* Kˣ) (hinj : Function.Injective χ₀) (hχ : ∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b)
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
    (perm : Equiv.Perm (FullGrid (Fin n) N)) (bad : Finset (FullGrid (Fin n) N))
    (hc : bad.card * ⌊x⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N))
    (hphase : ∀ κ : (ZMod N)ˣ, τ ζ = ZMod.stdAddChar κ.val →
      ∀ (u : Fin d → ℤ) (g : G),
      τ (globalShiftChar χ₀ (dualGrid label hi ho Q hf g₀ (flattenShift n) κ)
        (dualGrid_bijective label hi ho Q hf g₀ (flattenShift n) κ)
        (fun i => (u i : ZMod N)) g : K) =
      realPhase (Q484.FourierCut.gridPoint (flattenOne n N (perm g.toAdd))) u)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ g ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N g)) Ωᶜ)
    (hz : ∀ l, admissible l → ∀ f, letter l = Sum.inl f → ∀ a : Fin k₁ × β,
      ∃ (p : (Fin d → ℂ) → ℂ) (coeff : G → (Fin d → ℕ) → K),
        Z (l,a) = shiftedJet (jetIndices d J₀) (globalJetOrder G d J₀) 1 coeff ∧
        retainedJets Ω η L H b J₀ (symbolDirections M) p ∧
        ∀ g : G, perm g.toAdd ∉ bad → ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          τ (coeff g i) = holoMultiDeriv (symbolDirections M) i p
            (fun j => (Q484.FourierCut.gridPoint (flattenOne n N (perm g.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) :
    let e₀ := (targetEquiv N (targetWord k₁ (flattenShift n))).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin k₁) × β => χ₀
    let Q₀ := fun _ : (Fin k₁) × β => fun x : G => (shiftQ (flattenShift n) N x).toAdd
    let A := letterBlocks P₀ F₁ m J J₀ letter s Z w χ ζ Q₀
    let M₀ := fun _ : Fin k₁ => M
    let direction := pureCoordinates k₁ (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n))
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)

    let Sg := S₀.map (globalOrdered label hi ho Q hf k₁ g₀).toAddEquiv.toAddMonoidHom
    BoxWideFiber (Pwide := Pwide) (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (targetWord k₁ (flattenShift n)) Sg s P₀ τ A admissible M₀ direction side R tol Wmax := by
  intro e₀ P₀ χ Q₀ A M₀ direction R tol Sg
  obtain ⟨κ,he,_,p,_,finish⟩ := boxWideNodeTower (Pwide := Pwide) label hi ho Q hf (flattenShift n) M
    m J S₀ τ₀ ζ hζ h₀ e letter admissible s hright J₀ side x P Wmax τ g₀ Z χ₀ hinj hχ w hwτ hden hall
  apply finish
  exact boxNodePresented (Sg.map e₀) P₀ τ letter s admissible Z w χ ζ Q₀
    (fun _ => dualGrid label hi ho Q hf g₀ (flattenShift n) κ)
    (fun _ => dualGrid_bijective label hi ho Q hf g₀ (flattenShift n) κ) M e p
    (fun _ => dualGrid_mul label hi ho Q hf g₀ (flattenShift n) κ) (fun _ => hχ)
    x hx side L perm bad hc hr hp hs hb hbound hK hm hδ hL (fun _ => hphase κ he) hv hpoint hz
end Q484.Upper


