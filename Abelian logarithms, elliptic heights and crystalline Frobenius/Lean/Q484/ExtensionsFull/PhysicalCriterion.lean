import Q484.ExtensionsFull.GenericExclusion
import Q484.ExtensionsFull.ScaledShape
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
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Spectral IsDedekindDomain
set_option maxHeartbeats 24000000
theorem physicalCriterion {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (η : ℝ) (hη : 0 < η)
    (j d : ℕ) (hj : 2 ≤ j) (C z a₀ : ℝ) (hz : 2*((j:ℝ)+65) ≤ z) (ha₀ : 0 < a₀) (heq : a₀ = exponent d j) (hd : 0 < d) (e : ℕ)
    (widthExp massExp origExp rankConst : ℝ)
    (hw : widthExp + 20 ≤ C) (horig : 0 ≤ origExp) (hmass : massExp+1 ≤ 10*z)
 (cc : ℕ)
    {n : ℕ} (eqv : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) :
    ∀ (p : ℕ) [Fact p.Prime] (fieldExp : ℕ) (heightExp E nodeExp repExp localExp : ℝ),
    0 ≤ E → 0 ≤ repExp → ∀ {Γ : Type*} (plane : PlanarInput Γ),
    ∃ power : ℝ, 0 < power ∧ ∀ power' finalExp : ℝ, power < power' →
    max origExp power + 2 ≤ finalExp → ∀ᶠ i in atTop, 
    let M := seq i
    let R := smoothR M
    let A := auxU j M
    let N := M^j
    let x := gridY M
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
    let total := b*(collapsedFull P₁ (Fin j → β)).card
    let ℓ := gridS j M
    StandardExclusion M j d J₀ k N total ℓ A e β G P₀ R x a₀ power' widthExp massExp origExp finalExp rankConst η (deg i) cc p fieldExp heightExp E nodeExp repExp localExp := by
  intro p _ fieldExp heightExp E nodeExp repExp localExp hE hrepExp Γ plane
  obtain ⟨power,hp,run⟩ := genericExclusion scale j hj z a₀ ha₀ p fieldExp heightExp E nodeExp repExp localExp hE hrepExp plane
  refine ⟨power,hp,?_⟩
  intro power' finalExp hp' hfinal
  filter_upwards [scaleShape scale η hη hj hd eqv, run,
    scaledShapeFiber scale η hη j d hj C z a₀ hz ha₀ heq hd e power hp.le power' hp'
      widthExp massExp origExp finalExp rankConst hw horig hmass hfinal cc eqv] with i data finish physical
  intro M R A N x b β k J₀ G nz nb nj S₀ hindex coord P₀ P₁ total ℓ
  obtain ⟨_,hx,hr,_,_,_,hvol,hcard,_⟩ := data S₀ hindex coord
  exact finish d J₀ k N total ℓ e β G P₀ power' widthExp massExp origExp finalExp rankConst η cc
    _ _ hx hr hvol hcard (physical S₀ hindex coord)

#print axioms physicalCriterion
end Q484.ExtensionsFull
