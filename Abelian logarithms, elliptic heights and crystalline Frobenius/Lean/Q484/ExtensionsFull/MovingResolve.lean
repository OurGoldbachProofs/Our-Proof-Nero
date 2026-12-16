import Q484.ExtensionsFull.GenericResolution
import Q484.ExtensionsFull.GenericStageInput
import Q484.Upper.NodeVaryEnvelope
import Q484.ExtensionsFull.SharpDirect
namespace Q484.ExtensionsFull
open Q484.Upper
open Q484.Corners Q484.Smooth Q484.Compression Q484.Readout Q484.Criterion
open Q484.Tensor Q484.Scales Q484.Stopping Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem nodeMovingResolveEta {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (η : ℝ) (hη : 0 < η)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) {a : ℝ} (ha : 0 < a)
    (C z : ℝ) (e : ℕ) (hz : 2*((k:ℝ)+65) ≤ z)
    (power : ℝ) (hp : 0 ≤ power) (power' : ℝ) (hp' : power < power') :
    ∀ᶠ i in atTop,
    let m := seq i
    let D := deg i
    let N := m^k
    let R := smoothR m
    let β := Fin ⌈X m^3⌉₊
    let J := jetOrder m
    let J₀ := m*⌈R⌉₊^(k+65)
    let side := ⌊(m:ℝ)*(D:ℝ)^(2*a)*R^C⌋₊
    let tol := (2:ℝ)^(-3*precision a m D*R^power)
    ∀ direction : (Fin k → Fin d) → ℂ, (∀ g, ‖direction g‖ ≤ (m:ℝ)^e) →
    ∀ {ι T G K : Type} [Fintype ι] [Group G] [Fintype G] [DecidableEq G]
      [Field K] [NumberField K] [NeZero N] {k₃ w c : ℕ}
      (r₀ : (Fin k → Fin d) ≃ ι) (M L : Fin k → Matrix (Fin d) (Fin d) ℂ)
      (A : Matrix ι (Fin w) ℤ) (B : Matrix (Fin w) ι ℤ) (enum : Fin c ≃ ι)
      (u : Fin w → ℂ),
    (∀ t, L t * M t = 1) → (∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^e) →
    (∀ t i j, ‖L t i j‖ ≤ (m:ℝ)^e) →
    0 < w → w ≤ d^k → B*A = 1 →
    (∀ j, ‖fun t => A (enum t) j‖ ≤ (2:ℝ)^(m^2)) →
    (∀ j, sideMultiplier (fun j => ‖fun t => A (enum t) j‖) D (2*a*k) η j ≤ m) →
    (∀ j, ‖u j‖ ≤ (2:ℝ)^(m^2)) →
    (∀ g, ‖globalFullTransform M direction g - ∑ j, (A (r₀ g) j : ℂ)*u j‖ ≤
      (2:ℝ)^(-precision a m D*R^power')) →
    ∀ (P₀ : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
      [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)],
    let full := collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)
    let X₀ := Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    let Ξ := T × ((Fin k → ℤ) ⊕ Finset (Fin k))
    (Fintype.card X₀ : ℝ) ≤ 2^((auxU k m:ℝ)/2) →
    ∀ (t₀ : T) (Z : Ξ → Matrix X₀ X₀ K) (ψ : K →+* ℂ)
      (Sg : AddSubgroup (ι → ZMod N)) (Wmax : ℝ),
    Wmax ≤ 2^(precision a m D * R^(10*z)) →
    BoxSharpStageInputEta η (sharpδ := (2:ℝ)^(-4*precision a m D*R^power)) (Pwide := precision a m D) (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
      r₀ Sg P₀ ψ M direction side ⌈R⌉₊ tol Z Wmax →
    Sg.index = m → ∀ {r : ℕ}, FrequencyBudget Sg (ColumnMap N A).range r →
    BoxWideResolutionEta η (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
      Sg P₀ ψ tol Z A enum D a C (10*z) R := by
  filter_upwards [nodeVaryEnvelope scale hk hd ha C z hz e power hp,
    nodeSharpDirectEta η hη scale ha k d power hp power' hp', scale.D_top.eventually (eventually_ge_atTop 1)] with i env target hD
  intro m D N R β J J₀ side tol direction hdir ι T G K _ _ _ _ _ _ _ k₃ w c r₀ M L A B enum u hLM hM hL
    hw hw' hBA hA hq hu ht P₀ _ _ full X₀ Ξ hx t₀ Z ψ Sg Wmax hW model hi r hf
  have hprec : (m:ℝ) ≤ precision a m D := by
    unfold precision
    exact le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ D from hD)) (by positivity))
  exact model t₀ A B enum hBA hi hf hw rfl L hLM a C (10*z) R (2^(R^z))
    (target r₀ _ A B enum u hw' hBA hA hq hu ht) (env direction hdir M L hM hL _ hx) ⟨hprec,hW⟩

end Q484.ExtensionsFull




