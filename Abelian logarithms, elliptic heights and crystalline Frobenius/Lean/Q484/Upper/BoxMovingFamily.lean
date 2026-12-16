import Q484.Upper.LetterBlocks
import Q484.Upper.BoxMovingFiber
import Q484.Upper.NodeMovingResolve
import Q484.Upper.BoxWideNode
import Q484.Upper.BoxWideResolution
import Q484.Upper.BoxScaleVary
import Q484.Upper.ResolvedCard
import Q484.Upper.ResolvedScales

namespace Q484.Upper
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales Q484.Criterion Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

open NumberField MvPolynomial
theorem boxMovingFamily {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (j d : ℕ) (hj : 2 ≤ j) (C z a₀ : ℝ) (hz : 2*((j:ℝ)+65) ≤ z) (ha₀ : 0 < a₀) (hd : 0 < d) (e : ℕ) (power : ℝ) (hp : 0 ≤ power) :
    ∀ᶠ i in atTop, ∀ n₀ : ℕ, 0 < n₀ → n₀ ≤ d^j →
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
    ∀ {K : Type} [Field K] [NumberField K] {G ι : Type} [Nonempty β]
    [Group G] [Fintype G] [DecidableEq G] [Fintype ι] [NeZero N]

    (A' : Matrix ι (Fin n₀) ℤ) (enum : Fin b ≃ ι)
    (P₀ : (↥(allSelections (Fin j) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (B' : Matrix (Fin n₀) ι ℤ) (hBA : B' * A' = 1) {s : ℕ},

    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Ξ := (Fin s × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
    let v := fun t y => A' (enum y) t
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let V₀ := A*((waveIndices x).card+1)
    let side := ⌊(M:ℝ)*(deg i:ℝ)^(2*a₀)*R^C⌋₊
    let tol := (2:ℝ)^(-3*precision a₀ M (deg i)*R^power)
    ∀ {L₀ V : Type} [Field L₀] [Algebra L₀ K] [Algebra L₀ ℂ] {size : ℕ}
    (places : Finset (Ideal (𝓞 K)))
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (sign : Ξ → ℤ)
    (raw : Ξ × (Fin j × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (w : ↥(allSelections (Fin j) (β × Fin d)) → P₁ ⊕ (Fin j → β) → MvPolynomial V K)
    (χ : Fin j × β → G → G →* Kˣ) (ζ : K) (Q : Fin j × β → G → Fin d → ZMod N)
    (π : Ideal (𝓞 K) → G ≃* G)
    (r₀ : (Fin j → Fin d) ≃ ι)
    (hv : ∀ j, ‖v j‖ ≤ (2:ℝ)^(M^2))
    (hq : ∀ t, sideMultiplier (fun t => ‖v t‖) (deg i) (2*a₀*j) (1/2) t ≤ M)
    (t₀ : Fin s × Bool)
    {total r : ℕ} (T : ℝ) (hr : 0 < r) (hsel : total = b*full.card)
    (hn : j*(3*2^j) ≤ A) (hrT : (r:ℝ) ≤ 2*Real.exp T)
    (hT : Real.exp T ≤ (deg i:ℝ)^(((1/2:ℝ)/4)*(full.card:ℝ)))
    (hx : 0 < Fintype.card X) (hx₀ : Fintype.card X ≤ 2^(A/2)),
    let a := uniformActive (N^total) r V₀
    let Z := fun (v₀ : Ideal (𝓞 K)) (node : V → Fin size) =>
      letterBlocks P₀ full M J J₀ letter sign
        (fun i => (raw i).map (eval (fun i => ((node i).val : K))))
        (fun a b => eval (fun i => ((node i).val : K)) (w a b))
        (fun a i => (χ a i).comp (π v₀).symm.toMonoidHom) ζ Q
    r*V₀^1000 ≤ N^total →
    Fintype.card X = N^total * Fintype.card Y →
    a*r*Fintype.card Y ≤ 2^A →
    (((waveIndices x).card*(j*(3*2^j))*(8*A^500) : ℕ):ℝ) ≤ R^3 →
    (∀ v₀ ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L₀] ℂ),
      ∃ (Sg : AddSubgroup (ι → ZMod N)) (B L : Fin j → Matrix (Fin d) (Fin d) ℂ)
        (direction : (Fin j → Fin d) → ℂ) (u : Fin n₀ → ℂ) (Wmax : ℝ) (index : ℕ),
      (∀ g, ‖direction g‖ ≤ (M:ℝ)^e) ∧
      (∀ t, L t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (M:ℝ)^e) ∧
      (∀ t i j, ‖L t i j‖ ≤ (M:ℝ)^e) ∧ (∀ t, ‖u t‖ ≤ (2:ℝ)^(M^2)) ∧
      (∀ g, ‖globalFullTransform B direction g - ∑ t, (A' (r₀ g) t : ℂ)*u t‖ ≤ ((2:ℝ)^(M^4))⁻¹) ∧
      Wmax ≤ 2^(precision a₀ M (deg i)*R^(10*z)) ∧
      BoxSharpStageInput (sharpδ := (2:ℝ)^(-4*precision a₀ M (deg i)*R^power))
        (Pwide := precision a₀ M (deg i)) (k := k) (m := M) (J := J) (J₀ := J₀) (G := G)
        r₀ Sg P₀ φ.toRingHom B direction side ⌈R⌉₊ tol (Z v₀ node) Wmax ∧
      Sg.index = M ∧ FrequencyBudget Sg (ColumnMap N A').range index ∧
      (deg i : ℝ)^((1/2:ℝ) + 2*a₀*j*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤
        ((Sg ⊔ (ColumnMap N A').range).index : ℝ)) →
    ∀ v₀ ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L₀] ℂ),
      ∀ r₁, r₁ ≤ Fintype.card X/(2*A^500) →
    OrbitFiber (m₂:=M) (Z v₀ node) φ.toRingHom (fun t l => (t,l)) Y (Fin a) (Fin r) A r₁ x
      ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(precision a₀ M (deg i)*R^(3*(10*z)+1)))
      ((2:ℝ)^(precision a₀ M (deg i)*R^(2*(10*z+1)+1))) (tol+tol) := by
  filter_upwards [boxMovingFiber scale j d hj C z a₀ hz ha₀ hd e power hp] with i run
  intro n₀ hn₀ hdim M R A N x J b β k J₀ K _ _ G ι _ _ _ _ _ _ A' enum P₀ _ _ B' hBA s
  intro P₁ W₀ W full X Ξ v Y V₀ side tol L₀ V _ _ _ size places letter sign raw w χ ζ Q π r₀ hv hq t₀
  intro total r T hr hsel hn hrT hT hx hx₀ a Z hs hcard hsize hscale models v₀ hv₀ node φ r₁ hr₁
  have witness := models v₀ hv₀ node φ
  obtain ⟨Sg,B,L,direction,u,Wmax,index,hdir,hLB,hB,hL,hu,ht,hW,model,hi,hf,hprod⟩ := witness
  exact run n₀ hn₀ hdim Sg A' enum P₀ B' hBA φ.toRingHom (Z v₀ node) r₀ B L direction u
    hdir hLB hB hL hv hq hu ht t₀ Wmax hW model hi hf T hr hsel hn hrT hT hprod hx hx₀ hs hcard hsize hr₁ hscale

end Q484.Upper

