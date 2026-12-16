import Q484.Upper.BoxWideStageInput
import Q484.Upper.BoxWideResolution
noncomputable section
namespace Q484.Upper

open Q484.Corners
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {β T ι : Type} {d J₀ k₁ : ℕ} [Fintype β]
    [DecidableEq β] [hβ : Nonempty β]
    [Fintype ι]
    {N k m J : ℕ} [NeZero N]

local notation "W₀" => ((Fin k₁) × β → JetIndex d J₀)
local notation "S₁" => (allSelections (Fin k₁) (β × (Fin d)))
local notation "P₁" => ↥((fullSelectionIndices (Fin k₁) (β × (Fin d)))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin k₁) → β))

local notation "G₁" => ((Fin k₁) × (β × (Fin d)))

open Q484.Stopping
variable (r₀ : ((Fin k₁) → Fin d) ≃ ι) (Sg : AddSubgroup (ι → ZMod N))
local notation "Ξ" => (T × ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)))
local notation "S" => (Sg.map (targetEquiv N r₀).toAddMonoidHom)
local notation "Λ" => (S : Set (((Fin k₁) → (Fin d)) → ZMod N))
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W₀ × I₁)

open Q484.Tensor Q484.Scales

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
local notation "I₂" => ((Fin k₁) × β → JetIndex d J₀ × G)
local notation "Ω₂" => (T₁ × Y₁ × I₂)

variable (P₀ : (↥(allSelections (Fin k₁) (β × Fin d)) → ZMod N) → Prop) [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
local notation "X₀" => (Subtype P₀ × ((T₁ × ((Fin k₁) × β → G)) × W₀))

variable {K₀ : Type} [Field K₀] [NumberField K₀] (τ : K₀ →+* ℂ)
    (M₀ : (Fin k₁) → Matrix (Fin d) (Fin d) ℂ) (h : ((Fin k₁) → Fin d) → ℂ)
    (B R : ℕ) (tol : ℝ)

theorem boxWideResolve (Z : Ξ → Matrix X₀ X₀ K₀) (Wmax : ℝ) (t₀ : T)
    {n₀ n D₁ : ℕ} (A' : Matrix ι (Fin n₀) ℤ) (B' : Matrix (Fin n₀) ι ℤ)
    (enum : Fin n ≃ ι) {b : ℕ} (hsplit : B' * A' = 1) (hindex : Sg.index = m)
    (hfreq : FrequencyBudget Sg (ColumnMap N A').range b)
    (hw : 0 < n₀) (hN : N = m^k₁)
    (D' : Fin k₁ → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1)
    (a₀ C₁ z R₀ H : ℝ)
    (targets : GridTargets m D₁ a₀ r₀ (globalFullTransform M₀ h) A' enum)
    {b₁ H₁ v a : ℝ}
    (env : TowerEnvelope β N m J J₀ B R (Fintype.card X₀) D₁ R₀ z a₀ C₁ H ((2:ℝ)^(-4*precision a₀ m D₁)) tol b₁ H₁ v a M₀ D' h)
    (model : BoxWideStageInput (Pwide := precision a₀ m D₁)
      (k := k) (m := m) (J := J) (J₀ := J₀) (G := G) r₀ Sg P₀ τ M₀ h B R tol Z Wmax)
    (hm : (m:ℝ) ≤ precision a₀ m D₁)
    (hWmax : Wmax ≤ 2^(precision a₀ m D₁*R₀^z)) :
    BoxWideResolution (k := k) (m := m) (J := J) (J₀ := J₀) (G := G)
      Sg P₀ τ tol Z A' enum D₁ a₀ C₁ z R₀ := by
  exact model t₀ A' B' enum hsplit hindex hfreq hw hN D' hDM a₀ C₁ z R₀ H targets env ⟨hm,hWmax⟩

end Q484.Upper
