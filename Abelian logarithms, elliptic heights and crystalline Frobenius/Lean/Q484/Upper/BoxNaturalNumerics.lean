import Q484.FourierCut.NodeNumerics
import Q484.Upper.BoxNaturalWitness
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

open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false

open Filter
theorem boxNaturalNumerics {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (n k₁ : ℕ) (hk : 2 ≤ k₁) (a : ℝ) (ha : 0 < a)
    (e₁ d₀ : ℕ) (hd : k₁+75 ≤ d₀)
    (power : ℝ) (hpower : 0 ≤ power) (s C z₀ : ℝ) (hC : s+20 ≤ C)
    (hz₀ : ((d₀+10:ℕ):ℝ) ≤ 10*z₀) :
    ∀ᶠ i in atTop,
    let m := seq i
    let D := deg i
    let N := m^k₁
    let x := smoothR m
    let P := precision a m D
    let H := ⌈P * x^((d₀+6:ℕ):ℝ)⌉₊
    let b := ⌈P * x^(((d₀+6:ℕ):ℝ)+1+power+(k₁:ℝ)+70)⌉₊
    let L := ⌈P * x^s⌉₊
    let K₁ := (m:ℝ)^e₁
    let side := ⌊(m:ℝ)*(D:ℝ)^(2*a)*x^C⌋₊
    let J₀ := m * ⌈x⌉₊^(k₁+65)
    let β := Fin ⌈X m^3⌉₊

    ∀ {K T : Type} [Field K] [NumberField K] {k : ℕ} [NeZero N] [Nonempty β]
    (shift : Fin n → ZMod N)
    (M : Matrix (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) ℂ) (J : ℕ) (S₀ : AddSubgroup (((Fin k₁) → Letter (Fin n)) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin k₁) × β × Fin (Fintype.card (Fin 1 × Letter (Fin n))))
    (slot : T → Fin k₁ ↪ Fin k)

    (τ : K →+* ℂ) (g₀ : ((Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N)))
    (raw : (T × ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁))) × ((Fin k₁) × β) → Matrix (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) J₀ × (Multiplicative (FullGrid (Fin n) N))) (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) J₀ × (Multiplicative (FullGrid (Fin n) N))) (MvPolynomial (Fin n) K))
    (χ₀ : (Multiplicative (FullGrid (Fin n) N)) → (Multiplicative (FullGrid (Fin n) N)) →* Kˣ) (hinj : Function.Injective χ₀) (hχ : ∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b)
    (hpair : ∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (u : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℤ) (y : (Multiplicative (FullGrid (Fin n) N))),
      τ₀ (globalShiftChar χ₀ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
        (fun j => (u j : ZMod N)) y : K) = Complex.exp (2 * Real.pi * Complex.I *
          (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
            (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N))
    (anchor : Fin n → ℤ) (poly : MvPolynomial (Fin n) ℚ)
    {size : ℕ} (node : Fin n → Fin size)
    (hL : L ≤ m ^ 2) (hv : ∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ K₁)
    (bad : Finset (FullGrid (Fin n) N))
    (hc : bad.card * ⌊x⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N))
    {Ω : Set (Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℝ)} {η : ℝ}
    (hpoint : ∀ g ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N g)) Ωᶜ)
    (hz : ∀ l : (T × ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁))), boundedLetter m l.2 → ∀ f, towerLetter slot l = Sum.inl f → ∀ a : Fin k₁ × β,
      ∃ (p : (Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℂ) → ℂ) (coeff : (Multiplicative (FullGrid (Fin n) N)) → (Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℕ) → K),
        (raw (l,a)).map (MvPolynomial.eval (fun i => ((node i).val : K))) = shiftedJet (jetIndices (Fintype.card (Fin 1 × Letter (Fin n))) J₀) (globalJetOrder (Multiplicative (FullGrid (Fin n) N)) (Fintype.card (Fin 1 × Letter (Fin n))) J₀) 1 coeff ∧
        retainedJets Ω η L H b J₀ (symbolDirections M) p ∧
        ∀ g : (Multiplicative (FullGrid (Fin n) N)), nodeCenterPerm g₀.toEquiv g.toAdd ∉ bad → ∀ i : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℕ, (∑ j, i j) ≤ J₀ →
          τ (coeff g i) = holoMultiDeriv (symbolDirections M) i p
            (fun j => (Q484.FourierCut.gridPoint (flattenOne n N (nodeCenterPerm g₀.toEquiv g.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)),
    ∀ {w₀ count : ℕ} (A' : Matrix (Fin k₁ → Letter (Fin n)) (Fin w₀) ℤ) (enum : Fin count ≃ (Fin k₁ → Letter (Fin n)))
      (c : ℕ),
    let dir := nodeDirection (flattenShift n) k₁ poly anchor (Q484.Criterion.gridPoint anchor (some node))
    let r₀ := targetWord k₁ (flattenShift n)
    (∀ g, ‖dir g‖ ≤ (m:ℝ)^c) → M⁻¹ * M = 1 →
    (∀ i j, ‖M i j‖ ≤ (m:ℝ)^c) → (∀ i j, ‖M⁻¹ i j‖ ≤ (m:ℝ)^c) →
    (∃ u : Fin w₀ → ℂ, (∀ t, ‖u t‖ ≤ (2:ℝ)^(m^2)) ∧
      ∀ g, ‖globalFullTransform (fun _ : Fin k₁ => M) dir g - ∑ t, (A' (r₀ g) t : ℂ)*u t‖ ≤ ((2:ℝ)^(m^4))⁻¹) →

    (∀ g : CoordinateAut (Fin k₁ → Letter (Fin n)) N, let Y := S₀.map g.toAddEquiv.toAddMonoidHom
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
    let Q₀ := fun _ : (Fin k₁) × β => fun x : (Multiplicative (FullGrid (Fin n) N)) => (shiftQ (flattenShift n) N x).toAdd
    let A := letterBlocks P₀ (collapsedFull ↥((fullSelectionIndices (Fin k₁) (β × Fin (Fintype.card (Fin 1 × Letter (Fin n)))))ᶜ) ((Fin k₁) → β)) m J J₀ (towerLetter slot) towerSign Z w χ ζ Q₀
    let M₀ := fun _ : Fin k₁ => M
    let direction := direction₀
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P*x^power)

    ∃ (Sg : AddSubgroup ((Fin k₁ → Letter (Fin n)) → ZMod N)) (B L : Fin k₁ → Matrix (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) ℂ)
      (direction : (Fin k₁ → Fin (Fintype.card (Fin 1 × Letter (Fin n)))) → ℂ) (u : Fin w₀ → ℂ) (W : ℝ) (index : ℕ),
      (∀ g, ‖direction g‖ ≤ (m:ℝ)^c) ∧
      (∀ t, L t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (m:ℝ)^c) ∧
      (∀ t i j, ‖L t i j‖ ≤ (m:ℝ)^c) ∧ (∀ t, ‖u t‖ ≤ (2:ℝ)^(m^2)) ∧
      (∀ g, ‖globalFullTransform B direction g - ∑ t, (A' (r₀ g) t : ℂ)*u t‖ ≤ ((2:ℝ)^(m^4))⁻¹) ∧
      W ≤ 2^(P*x^(10*z₀)) ∧
      BoxSharpStageInput (sharpδ := (2:ℝ)^(-4*P*x^power)) (Pwide := P) (m := m) (J := J) (J₀ := J₀) («G» := (Multiplicative (FullGrid (Fin n) N))) (k := k)
        r₀ Sg P₀ τ B direction side R tol A W ∧
      Sg.index = m ∧ FrequencyBudget Sg (ColumnMap N A').range index ∧
      (D:ℝ)^((1/2:ℝ)+2*a*k₁*(w₀:ℝ)) * (∏ t, ‖fun j => A' (enum j) t‖) ≤
        ((Sg ⊔ (ColumnMap N A').range).index : ℝ) := by
  filter_upwards [node_numerics_precise scale hk ha e₁ (Fintype.card (Fin 1 × Letter (Fin n))) d₀ hd hpower s C hC] with i hnum
  intro m D N x P H b L K₁ side J₀ β K T _ _ k _ _ shift M J S₀ τ₀ ζ hζ h₀ e slot
  intro τ g₀ raw χ₀ hinj hχ hpair anchor poly size node hL hv bad hc Ω η hpoint hz
  intro w₀ count A' enum c dir r₀ hdir hiM hM hI approx good prod
  obtain ⟨hx,hr,hp,hs,hb,hbound,budget⟩ := hnum
  obtain ⟨hm,hδ⟩ := budget hL
  let Wmax := (2:ℝ)^(P*x^((d₀+10:ℕ):ℝ))
  have hW : Wmax ≤ 2^(P*x^(10*z₀)) := by
    have hP : 0 ≤ P := by unfold P precision; positivity
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num : (1:ℝ) ≤ 2) hx) hz₀) hP)
  exact boxNaturalWitness shift M m J S₀ τ₀ ζ hζ h₀ e slot J₀ side x P Wmax power τ g₀ raw χ₀
    hinj hχ hpair anchor poly node L H b K₁ hx hr hp hs (hb e) hbound (by unfold K₁; positivity)
    hm hδ hL hv bad hc hpoint hz A' enum D a z₀ c hdir hiM hM hI approx hW good prod
end Q484.Upper




