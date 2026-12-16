import Q484.ExtensionsFull.MovingResolve
import Q484.ExtensionsFull.WideNode
import Q484.Upper.BoxWideResolution
import Q484.Upper.BoxScaleVary
import Q484.Upper.ResolvedCard
import Q484.Upper.ResolvedScales

namespace Q484.ExtensionsFull
open Q484.Upper
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales Q484.Criterion Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

theorem boxMovingFiberEta {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (η : ℝ) (hη : 0 < η)
    (j d : ℕ) (hj : 2 ≤ j) (C z a₀ : ℝ) (hz : 2*((j:ℝ)+65) ≤ z) (ha₀ : 0 < a₀) (hd : 0 < d) (e : ℕ) (power : ℝ) (hp : 0 ≤ power) (power' : ℝ) (hp' : power < power') :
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
    (Sg : AddSubgroup (ι → ZMod N))
    (A' : Matrix ι (Fin n₀) ℤ) (enum : Fin b ≃ ι)
    (P₀ : (↥(allSelections (Fin j) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (B' : Matrix (Fin n₀) ι ℤ) (hBA : B' * A' = 1) {s : ℕ},
    let d₀ := (Sg ⊔ (ColumnMap N A').range).index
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
    ∀ (τ : K →+* ℂ) (Z : Ξ → Matrix X X K)
    (r₀ : (Fin j → Fin d) ≃ ι) (B L : Fin j → Matrix (Fin d) (Fin d) ℂ)
    (direction : (Fin j → Fin d) → ℂ) (u : Fin n₀ → ℂ)
    (hdir : ∀ g, ‖direction g‖ ≤ (M:ℝ)^e)
    (hLB : ∀ t, L t * B t = 1) (hB : ∀ t i j, ‖B t i j‖ ≤ (M:ℝ)^e)
    (hL : ∀ t i j, ‖L t i j‖ ≤ (M:ℝ)^e)
    (hv : ∀ j, ‖v j‖ ≤ (2:ℝ)^(M^2))
    (hq : ∀ t, sideMultiplier (fun t => ‖v t‖) (deg i) (2*a₀*j) η t ≤ M)
    (hu : ∀ t, ‖u t‖ ≤ (2:ℝ)^(M^2))
    (ht : ∀ g, ‖globalFullTransform B direction g - ∑ t, (A' (r₀ g) t : ℂ)*u t‖ ≤ (2:ℝ)^(-precision a₀ M (deg i)*R^power'))
    (t₀ : Fin s × Bool) (Wmax : ℝ) (hW : Wmax ≤ 2^(precision a₀ M (deg i)*R^(10*z)))
    (model : BoxWideFiber
      (Pwide := precision a₀ M (deg i)) (k := k) (m := M) (J := J) (J₀ := J₀) (G := G)
      r₀ Sg towerSign P₀ τ Z (fun l => boundedLetter M l.2) B direction side ⌈R⌉₊ tol Wmax)
    (hi : Sg.index = M) {index : ℕ} (hf : FrequencyBudget Sg (ColumnMap N A').range index)
    {total r r₁ : ℕ} (T : ℝ) (hr : 0 < r) (hsel : total = b*full.card)
    (hn : j*(3*2^j) ≤ A) (hrT : (r:ℝ) ≤ 2*Real.exp T)
    (hT : Real.exp T ≤ (deg i:ℝ)^((η/4)*(full.card:ℝ)))
    (hprod : (deg i : ℝ)^(η + 2*a₀*j*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤ (d₀ : ℝ))
    (hx : 0 < Fintype.card X) (hx₀ : Fintype.card X ≤ 2^(A/2)),
    let a := uniformActive (N^total) r V₀
    r*V₀^1000 ≤ N^total →
    Fintype.card X = N^total * Fintype.card Y →
    a*r*Fintype.card Y ≤ 2^A →
    r₁ ≤ Fintype.card X/(2*A^500) →
    (((waveIndices x).card*(j*(3*2^j))*(8*A^500) : ℕ):ℝ) ≤ R^3 →
    OrbitFiber (m₂:=M) Z τ (fun t l => (t,l)) Y (Fin a) (Fin r) A r₁ x
      ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(precision a₀ M (deg i)*R^(3*(10*z)+1)))
      ((2:ℝ)^(precision a₀ M (deg i)*R^(2*(10*z+1)+1))) (tol+tol) := by
  filter_upwards [nodeMovingResolveEta scale η hη hj hd ha₀ C z e hz power hp power' hp',
    boxWideNodeEta scale η hη j d hj C (10*z) a₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j]) ha₀] with i solveAt produce
  intro n₀ hn₀ hdim M R A N x J b β k J₀ K _ _ G ι _ _ _ _ _ _ Sg A' enum P₀ _ _ B' hBA s
  intro d₀ P₁ W₀ W full X Ξ v Y V₀ side tol τ Z r₀ B L direction u hdir hLB hB hL hv hq hu ht t₀ Wmax hW model hi index hf
  intro total r r₁ T hr hsel hn hrT hT hprod hx hx₀
  have hsize : (Fintype.card X:ℝ) ≤ 2^((A:ℝ)/2) := by
    have h₀ : (Fintype.card X:ℝ) ≤ (2:ℝ)^(A/2:ℕ) := by exact_mod_cast hx₀
    rw [← Real.rpow_natCast (2:ℝ) (A/2)] at h₀
    apply h₀.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast Nat.div_mul_le_self A 2
  have res := solveAt direction hdir r₀ B L A' B' enum u hLB hB hL hn₀ hdim hBA hv hq hu ht
    P₀ hsize t₀ Z τ Sg Wmax hW (boxSharpStageInputEta η r₀ Sg P₀ τ B direction side ⌈R⌉₊ tol Z Wmax model) hi hf
  exact produce n₀ hn₀ hdim Sg A' enum P₀ B' hBA τ tol Z res
    (r₁ := r₁) T hr hsel hn hrT hT hprod hx hx₀

#print axioms boxMovingFiberEta
end Q484.ExtensionsFull


