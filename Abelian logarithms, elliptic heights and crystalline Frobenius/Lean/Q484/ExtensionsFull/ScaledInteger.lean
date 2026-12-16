import Q484.ExtensionsFull.LocalizedInteger
import Q484.ExtensionsFull.LocalizeScaled
namespace Q484.ExtensionsFull
open Q484.NodeVary Q484.MovingCompare
open Q484.Upper
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales Q484.Criterion Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

open NumberField MvPolynomial
open Q484.General Q484.Local
theorem scaledIntegerFiber {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (η : ℝ) (hη : 0 < η)
    (j d : ℕ) (hj : 2 ≤ j) (C z a₀ : ℝ) (hz : 2*((j:ℝ)+65) ≤ z) (ha₀ : 0 < a₀) (heq : a₀ = exponent d j) (hd : 0 < d) (e : ℕ) (power : ℝ) (hp : 0 ≤ power) (power' : ℝ) (hp' : power < power')
    (widthExp massExp origExp finalExp rankConst : ℝ)
    (hw : widthExp + 20 ≤ C) (horig : 0 ≤ origExp) (hmass : massExp+1 ≤ 10*z)
    (hfinal : max origExp power + 2 ≤ finalExp) :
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
    ∀ {K : Type} [Field K] [NumberField K] {G : Type} [Nonempty β] [Nonempty (Fin j)]
    [Group G] [Fintype G] [DecidableEq G] [NeZero N]

    (P₀ : (↥(allSelections (Fin j) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    {s : ℕ},

    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Ξ := (Fin s × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let V₀ := A*((waveIndices x).card+1)
    let tol := (2:ℝ)^(-3*precision a₀ M (deg i)*R^power)
    ∀ {L₀ V : Type} [Field L₀] [Algebra L₀ K] [Algebra L₀ ℂ] {size : ℕ}
    (places : Finset (Ideal (𝓞 K)))
    (grid : Ideal (𝓞 K) → V → Fin size → ℤ)
    (reps : Ideal (𝓞 K) → (V → Fin size) → Finset (K →ₐ[L₀] ℂ))
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (coord : Fin k ≃ Fin j × β × Fin d)
    (raw : Ξ × (Fin j × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (w : ↥(allSelections (Fin j) (β × Fin d)) → P₁ ⊕ (Fin j → β) → MvPolynomial V K)
    (χ : Fin j × β → G → G →* Kˣ) (ζ : K) (Q : Fin j × β → G → Fin d → ZMod N)
    (π : Ideal (𝓞 K) → G ≃* G)
    (t₀ : Fin s × Bool)
    {total r : ℕ} (T : ℝ) (hr : 0 < r) (hsel : total = b*full.card)
    (hn : j*(3*2^j) ≤ A) (hrT : (r:ℝ) ≤ 2*Real.exp T)
    (hT : Real.exp T ≤ (deg i:ℝ)^((η/4)*(full.card:ℝ)))
    (hx : 0 < Fintype.card X) (hx₀ : Fintype.card X ≤ 2^(A/2)),
    let a := uniformActive (N^total) r V₀
    r*V₀^1000 ≤ N^total →
    Fintype.card X = N^total * Fintype.card Y →
    a*r*Fintype.card Y ≤ 2^A →
    (((waveIndices x).card*(j*(3*2^j))*(8*A^500) : ℕ):ℝ) ≤ R^3 →
    (∀ v₀ ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L₀] ℂ), φ ∈ reps v₀ node →
      ∃ (Sg : AddSubgroup ((Fin j → Fin d) → ZMod N)) (B L : Fin j → Matrix (Fin d) (Fin d) ℂ)
        (direction : (Fin j → Fin d) → ℂ)
        (space : Submodule ℚ ((Fin j → Fin d) → ℚ)),
      (∀ g, ‖direction g‖ ≤ (M:ℝ)^e) ∧
      (∀ t, L t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (M:ℝ)^e) ∧
      (∀ t i j, ‖L t i j‖ ≤ (M:ℝ)^e) ∧
      Metric.infDist (WithLp.toLp 2 (globalFullTransform B direction) :
        EuclideanSpace ℂ (Fin j → Fin d)) (complexSpace space : Set _) ≤
          (2:ℝ)^(-precision a₀ M (deg i)*R^power') ∧
      LocalizeRaw (Equiv.refl _) Sg P₀ φ.toRingHom
        (fun p => (raw p).map (eval (fun i => (grid v₀ i (node i) : K))))
        letter (fun l => boundedLetter M l.2) B direction
        (fun a b => eval (fun i => (grid v₀ i (node i) : K)) (w a b))
        (fun a i => (χ a i).comp (π v₀).symm.toMonoidHom) ζ Q
        ⌈precision a₀ M (deg i)*R^widthExp⌉₊ ((2:ℝ)^(precision a₀ M (deg i)*R^massExp))
        ((2:ℝ)^(precision a₀ M (deg i)*R^origExp)) ((2:ℝ)^(-precision a₀ M (deg i)*R^finalExp))
        (rankConst*R^(-30:ℝ)) ∧
      Sg.index = M ∧
      satisfies Sg (deg i) η space) →
    ∀ (perm : Ideal (𝓞 K) → Equiv.Perm (JetIndex d J₀ × G))
      (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (maskCorr : Matrix X X K)
      (lift : Ideal (𝓞 K) → Ξ × (Fin j × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (hπ : ∀ v ∈ places, ∀ j b, perm v (j,b) = (j,π v b))
      {bad n b₀ c r₁ : ℕ} (hpos : 0 < n)
      (hl : ∀ v ∈ places, ∀ i, (lift v i).rank ≤ bad + (1 - corr).rank)
      (hc : (1 - corr).rank * n ≤ 2 * c * Fintype.card (JetIndex d J₀ × G))
      (hb : bad * n ≤ Fintype.card (JetIndex d J₀ × G) * b₀)
      (hstage : 1 ≤ A),
    let U := fun v i => waveShear (perm v) (raw i) * (waveShear (perm v) corr).map MvPolynomial.C + (lift v i).map MvPolynomial.C
    let P := movingMaskPolynomial P₀ full M J J₀ letter (movingBlocks P₀ full M J J₀ towerSign w χ ζ Q) maskCorr
    r₁ + (waveIndices x).card * (j * (3 * 2^j) * (1 - maskCorr).rank) ≤ Fintype.card X / (4 * A^500) →
    (waveIndices x).card * (j * (3 * 2^j) * (Fintype.card (Fin j × β) * (b₀ + 4*c))) *
      (4 * A^500) ≤ n →
    ∀ v₀ ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L₀] ℂ), φ ∈ reps v₀ node →
    OrbitFiber (m₂:=M) (fun l => (P (U v₀) l).map (eval (fun i => (grid v₀ i (node i) : K))))
      φ.toRingHom (fun t l => (t,l)) Y (Fin a) (Fin r) A r₁ x
      ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(precision a₀ M (deg i)*R^(3*(10*z)+1)))
      ((2:ℝ)^(precision a₀ M (deg i)*R^(2*(10*z+1)+1))) (tol+tol) := by
  filter_upwards [localizedIntegerFiber scale η hη j d hj C z a₀ hz ha₀ heq hd e power hp power' hp',
    localizeScaled scale hj ha₀ d hd widthExp C hw massExp origExp power z finalExp
      horig hmass hfinal rankConst] with i run localize
  intro M R A N x J b β k J₀ K _ _ G _ _ _ _ _ _ P₀ _ _ s
  intro P₁ W₀ W full X Ξ Y V₀ tol L₀ V _ _ _ size places grid reps letter coord raw w χ ζ Q π t₀
  intro total r T hr hsel hn hrT hT hx hx₀ a hs hcard hsize hscale models
  refine run P₀ places grid reps letter coord raw w χ ζ Q π t₀ T hr hsel hn hrT hT
    hx hx₀ hs hcard hsize hscale ?_
  intro v₀ hv₀ node φ hφ
  obtain ⟨Sg,B,L,direction,space,hdir,hLB,hB,hL,dist,model,hi,budget⟩ :=
    models v₀ hv₀ node φ hφ
  refine ⟨Sg,B,L,direction,(2:ℝ)^(precision a₀ M (deg i)*R^(10*z)),space,hdir,hLB,hB,hL,
    dist,le_rfl,?_,hi,budget⟩
  exact localize (Equiv.refl _) Sg P₀ φ.toRingHom _ letter (fun l => boundedLetter M l.2)
    B direction coord _ _ ζ Q model

#print axioms scaledIntegerFiber
end Q484.ExtensionsFull
