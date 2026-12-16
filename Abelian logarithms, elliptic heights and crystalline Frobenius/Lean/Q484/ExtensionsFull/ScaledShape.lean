import Q484.ExtensionsFull.ScaledOrbitGeneric
namespace Q484.ExtensionsFull
open Q484.NodeVary Q484.MovingCompare
open Q484.Upper Q484.Main Q484.Corners Q484.Stopping
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales Q484.Criterion Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

open NumberField MvPolynomial
open Q484.General Q484.Local
private theorem shapeCardFin {a r H s D A : ℕ}
    (h : 0 < a ∧ 0 < r ∧ 0 < H ∧
      Real.logb 2 ((a:ℝ)*r*H) ≤ (s:ℝ) + Real.logb 2 D + 1/(A:ℝ)^201 ∧
      7 + 600 * Real.logb 2 A ≤ (s:ℝ) - Real.logb 2 a - 2 * Real.logb 2 H ∧
      (⌊(a:ℝ)*r*H*((A:ℝ)^500)⁻¹⌋₊:ℝ) / ((a:ℝ)*r*H) ≤ ((A:ℝ)^500)⁻¹) :
    let a' := Fintype.card (Fin a)
    let r' := Fintype.card (Fin r)
    let ρ := ⌊(a':ℝ)*r'*H*((A:ℝ)^500)⁻¹⌋₊
    0 < a' ∧ 0 < r' ∧ 0 < H ∧
      Real.logb 2 ((a':ℝ)*r'*H) ≤ (s:ℝ) + Real.logb 2 D + 1/(A:ℝ)^201 ∧
      7 + 600 * Real.logb 2 A ≤ (s:ℝ) - Real.logb 2 a' - 2 * Real.logb 2 H ∧
      (ρ:ℝ) / ((a':ℝ)*r'*H) ≤ ((A:ℝ)^500)⁻¹ := by
  simpa only [Fintype.card_fin] using h

set_option backward.isDefEq.respectTransparency false in
theorem scaledShapeFiber {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (η : ℝ) (hη : 0 < η)
    (j d : ℕ) (hj : 2 ≤ j) (C z a₀ : ℝ) (hz : 2*((j:ℝ)+65) ≤ z) (ha₀ : 0 < a₀) (heq : a₀ = exponent d j) (hd : 0 < d) (e : ℕ) (power : ℝ) (hp : 0 ≤ power) (power' : ℝ) (hp' : power < power')
    (widthExp massExp origExp finalExp rankConst : ℝ)
    (hw : widthExp + 20 ≤ C) (horig : 0 ≤ origExp) (hmass : massExp+1 ≤ 10*z)
    (hfinal : max origExp power + 2 ≤ finalExp) (cc : ℕ)
    {n : ℕ} (eqv : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) :
    ∀ᶠ i in atTop, 
    let M := seq i
    let R := smoothR M
    let A := auxU j M
    let N := M^j
    let x := gridY M
    let J := jetOrder M
    let b := d^j
    let β := Fin ⌈X M^3⌉₊
    let k := j*(⌈X M^3⌉₊*d)
    let J₀ := M*⌈R⌉₊^(j+65)
    let G := Multiplicative (FullGrid (Fin n) N)
    ∀ [NeZero N] [Nonempty β] [Nonempty (Fin j)]
      (S₀ : AddSubgroup ((Fin j → Letter (Fin n)) → ZMod N)), S₀.index = M →
      (Fin k ≃ Fin j × β × Fin d) →
    let P₀ := allowedLabels β (S₀.map (targetEquiv N (targetWord j eqv)).toAddMonoidHom : Set ((Fin j → Fin d) → ZMod N))
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let total := b*full.card
    let ℓ := gridS j M
    let s := total*ℓ
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let V₀ := A*((waveIndices x).card+1)
    let tol := (2:ℝ)^(-3*precision a₀ M (deg i)*R^power)
    let H := Fintype.card Y
    let D := Fintype.card (sliceData H total N ℓ)
    let T := Real.log D + Real.log H + 1 + 7*Real.log 2 + 600*Real.log A
    let r := ⌈Real.exp T⌉₊
    let a := uniformActive (N^total) r V₀
    let a' := Fintype.card (Fin a)
    let r' := Fintype.card (Fin r)
    let ρ := ⌊(a':ℝ)*r'*H*((A:ℝ)^500)⁻¹⌋₊
    1 ≤ A ∧ j*(3*2^j) ≤ A ∧ 0 < D ∧ ((s:ℝ) + Real.logb 2 D ≤ (A:ℝ)/2) ∧ s ≤ A ∧
    (0 < a' ∧ 0 < r' ∧ 0 < H ∧
      Real.logb 2 ((a':ℝ)*r'*H) ≤ (s:ℝ) + Real.logb 2 D + 1/(A:ℝ)^201 ∧
      7 + 600 * Real.logb 2 A ≤ (s:ℝ) - Real.logb 2 a' - 2 * Real.logb 2 H ∧
      (ρ:ℝ) / ((a':ℝ)*r'*H) ≤ ((A:ℝ)^500)⁻¹) ∧
    StandardOrbit M j d J₀ k N s a r A e β G P₀ R x tol a₀ power' widthExp massExp origExp finalExp rankConst η z (deg i) cc := by
  filter_upwards [scaledOrbitGeneric scale η hη j d hj C z a₀ hz ha₀ heq hd e power hp power' hp'
    widthExp massExp origExp finalExp rankConst hw horig hmass hfinal cc,
    scaleShape scale η hη hj hd eqv, node_floor scale (show 0 < j by omega)] with i run sizeData floor
  intro M R A N x J b β k J₀ G nz nb nj S₀ hindex coord P₀ P₁ W₀ W full total ℓ s Y V₀ tol
  intro H D T r a a' r' ρ
  obtain ⟨hx,hx₀,hr,hn,hrT,hT,hs,hcard,hsize,hscale,dims⟩ := sizeData S₀ hindex coord
  obtain ⟨hu,hsteps,hdim,hwidth,shape⟩ := shapeOfDimensions dims floor hs
  have hstep : s + 1 ≤ A := dims.2.2.2.2.1
  refine ⟨le_trans (by decide : 1 ≤ 40) hu, hn, hdim, hwidth, (Nat.le_succ s).trans hstep, ?_, ?_⟩
  · exact shapeCardFin (a := a) (r := r) (H := H) (s := s) (D := D) (A := A) shape
  · exact run (G := G) (s := s) P₀ hsteps coord r T hr hn hrT hT hx hx₀ hs hcard hsize hscale

#print axioms scaledShapeFiber
end Q484.ExtensionsFull

