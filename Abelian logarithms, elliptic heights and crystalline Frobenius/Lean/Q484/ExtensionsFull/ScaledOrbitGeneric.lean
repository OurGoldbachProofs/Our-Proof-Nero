import Q484.ExtensionsFull.ScaledCorrected
import Q484.ExtensionsFull.ScaleShape
import Q484.ExtensionsFull.Shape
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
def StandardOrbit (M j d J₀ k N s a r A e : ℕ) (β G : Type)
    [NeZero N] [Nonempty β] [Fintype β] [DecidableEq β] [Nonempty (Fin j)] [Group G] [Fintype G] [DecidableEq G]
    (P₀ : (↥(allSelections (Fin j) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (R x tol a₀ power' widthExp massExp origExp finalExp rankConst η z : ℝ)
    (degree cc : ℕ) : Prop :=
    let J := jetOrder M
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Ξ := (Fin s × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    ∀ {K : Type} [Field K] [NumberField K] {L₀ V : Type} [Field L₀] [Algebra L₀ K] [Algebra L₀ ℂ] {size : ℕ}
    (places : Finset (Ideal (𝓞 K)))
    (grid : Ideal (𝓞 K) → V → Fin size → ℤ)
    (reps : Ideal (𝓞 K) → (V → Fin size) → Finset (K →ₐ[L₀] ℂ))
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (raw : Ξ × (Fin j × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (w : ↥(allSelections (Fin j) (β × Fin d)) → P₁ ⊕ (Fin j → β) → MvPolynomial V K)
    (χ : Fin j × β → G → G →* Kˣ) (ζ : K) (Q : Fin j × β → G → Fin d → ZMod N)
    (π : Ideal (𝓞 K) → G ≃* G),
    (∀ v₀ ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L₀] ℂ), φ ∈ reps v₀ node →
      ∃ (Sg : AddSubgroup ((Fin j → Fin d) → ZMod N)) (B L : Fin j → Matrix (Fin d) (Fin d) ℂ)
        (direction : (Fin j → Fin d) → ℂ)
        (space : Submodule ℚ ((Fin j → Fin d) → ℚ)),
      (∀ g, ‖direction g‖ ≤ (M:ℝ)^e) ∧
      (∀ t, L t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (M:ℝ)^e) ∧
      (∀ t i j, ‖L t i j‖ ≤ (M:ℝ)^e) ∧
      Metric.infDist (WithLp.toLp 2 (globalFullTransform B direction) :
        EuclideanSpace ℂ (Fin j → Fin d)) (complexSpace space : Set _) ≤
          (2:ℝ)^(-precision a₀ M degree*R^power') ∧
      LocalizeRaw (Equiv.refl _) Sg P₀ φ.toRingHom
        (fun p => (raw p).map (eval (fun i => (grid v₀ i (node i) : K))))
        letter (fun l => boundedLetter M l.2) B direction
        (fun a b => eval (fun i => (grid v₀ i (node i) : K)) (w a b))
        (fun a i => (χ a i).comp (π v₀).symm.toMonoidHom) ζ Q
        ⌈precision a₀ M degree*R^widthExp⌉₊ ((2:ℝ)^(precision a₀ M degree*R^massExp))
        ((2:ℝ)^(precision a₀ M degree*R^origExp)) ((2:ℝ)^(-precision a₀ M degree*R^finalExp))
        (rankConst*R^(-30:ℝ)) ∧
      Sg.index = M ∧
      satisfies Sg degree η space) →
    ∀ (perm : Ideal (𝓞 K) → Equiv.Perm (JetIndex d J₀ × G))
      (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (maskCorr : Matrix X X K)
      (U₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (lift : Ideal (𝓞 K) → BoundedAlphabet ((Fin s × Bool) × (Fin j × β)) j M →
        Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (bad : ↥places → ℕ)
      (hπ : ∀ v ∈ places, ∀ j b, perm v (j,b) = (j,π v b))
      (hl : ∀ v : ↥places, ∀ i, (lift v.val i).rank ≤
        bad v * Fintype.card (JetIndex d J₀) + (1-U₀).rank + (1-corr).rank)
      (hc : (1-corr).rank * ⌊R⌋₊^29 ≤ 2*cc*Fintype.card (JetIndex d J₀ × G))
      (hb : ∀ v, bad v * ⌊R⌋₊^29 ≤ Fintype.card G)
      (hU : ((1-U₀).rank:ℝ)*R^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(cc:ℝ)))
      (hm : ((1-maskCorr).rank:ℝ)*R^29 ≤ (Fintype.card X:ℝ)*(8*(cc:ℝ))),
    let r₁ := Fintype.card X / (8*A^500)
    let U := fun v i => waveShear (perm v) (raw i) * (waveShear (perm v) corr).map (MvPolynomial.C : K →+* MvPolynomial V K) + (boundedLift M lift v i).map (MvPolynomial.C : K →+* MvPolynomial V K)
    let P := movingMaskPolynomial P₀ full M J J₀ letter (movingBlocks P₀ full M J J₀ towerSign w χ ζ Q) maskCorr
    ∀ v₀ ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L₀] ℂ), φ ∈ reps v₀ node →
    OrbitFiber (m₂:=M) (fun l => (P (U v₀) l).map (eval (fun i => (grid v₀ i (node i) : K))))
      φ.toRingHom (fun t l => (t,l)) Y (Fin a) (Fin r) A r₁ x
      ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(precision a₀ M degree*R^(3*(10*z)+1)))
      ((2:ℝ)^(precision a₀ M degree*R^(2*(10*z+1)+1))) (tol+tol)

theorem scaledOrbitGeneric {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (η : ℝ) (hη : 0 < η)
    (j d : ℕ) (hj : 2 ≤ j) (C z a₀ : ℝ) (hz : 2*((j:ℝ)+65) ≤ z) (ha₀ : 0 < a₀) (heq : a₀ = exponent d j) (hd : 0 < d) (e : ℕ) (power : ℝ) (hp : 0 ≤ power) (power' : ℝ) (hp' : power < power')
    (widthExp massExp origExp finalExp rankConst : ℝ)
    (hw : widthExp + 20 ≤ C) (horig : 0 ≤ origExp) (hmass : massExp+1 ≤ 10*z)
    (hfinal : max origExp power + 2 ≤ finalExp) (cc : ℕ) :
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
    ∀ {G : Type} [Nonempty β] [Nonempty (Fin j)] [Group G] [Fintype G] [DecidableEq G] [NeZero N]
    (P₀ : (↥(allSelections (Fin j) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    {s : ℕ}, 0 < s → (Fin k ≃ Fin j × β × Fin d) →
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let total := b*full.card
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let V₀ := A*((waveIndices x).card+1)
    let tol := (2:ℝ)^(-3*precision a₀ M (deg i)*R^power)
    ∀ (r : ℕ) (T : ℝ), 0 < r → j*(3*2^j) ≤ A → (r:ℝ) ≤ 2*Real.exp T →
    Real.exp T ≤ (deg i:ℝ)^((η/4)*(full.card:ℝ)) →
    0 < Fintype.card X → Fintype.card X ≤ 2^(A/2) →
    let a := uniformActive (N^total) r V₀
    r*V₀^1000 ≤ N^total →
    Fintype.card X = N^total * Fintype.card Y →
    a*r*Fintype.card Y ≤ 2^A →
    (((waveIndices x).card*(j*(3*2^j))*(8*A^500) : ℕ):ℝ) ≤ R^3 →
    StandardOrbit M j d J₀ k N s a r A e β G P₀ R x tol a₀ power' widthExp massExp origExp finalExp rankConst η z (deg i) cc := by
  filter_upwards [scaledCorrectedFiber scale η hη j d hj C z a₀ hz ha₀ heq hd e power hp power' hp'
    widthExp massExp origExp finalExp rankConst hw horig hmass hfinal cc] with i run
  intro M R A N x J b β k J₀ G _ _ _ _ _ _ P₀ _ _ s hsteps coord P₁ W₀ W full X total Y V₀ tol
  intro r T hr hn hrT hT hx hx₀ a hs hcard hsize hscale
  unfold StandardOrbit
  intro J' P₁' W₀' W' full' X' Ξ' Y' K _ _ L₀ V _ _ _ size places grid reps letter raw w χ ζ Q π models
  exact run (G := G) (s := s) (K := K) (L₀ := L₀) (V := V) (size := size)
    (total := total) (r := r) P₀ places grid reps letter coord raw w χ ζ Q π
    (⟨0,hsteps⟩,false) T hr rfl hn hrT hT hx hx₀ hs hcard hsize hscale models

end Q484.ExtensionsFull

