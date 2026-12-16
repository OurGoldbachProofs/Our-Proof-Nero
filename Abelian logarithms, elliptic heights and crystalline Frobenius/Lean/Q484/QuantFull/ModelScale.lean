import Q484.QuantFull.LocalizedScale
import Q484.CompareFull.LocalModel
namespace Q484.CompareFull
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {F G : Type} [Field F] [Group G] [Fintype G] [DecidableEq G]

variable {k d m : ℕ} [NeZero (m^k)]
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)

theorem LocalModel.localizedTheta [Nonempty β]
    {θ D E : ℝ} (hD : 0 ≤ D) {target : Option ℝ} {power : ℕ} {K C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d) → ℂ} {τ : F →+* ℂ}
    {q : R₀ → G → Fin d → ZMod (m^k)} {χ : R₀ → G → G →* Fˣ}
    {h₀ : (Fin k → Fin d) → F} {ζ : F}
    {left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F}
    (model : LocalModel (D^((1+θ)/2)) E target power K C g direction τ q χ h₀ ζ left)
    (hk : 0 < k) (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))) (hindex : S.index = m)
    (idx : Fin (k*(⌈(X m)^3⌉₊*d)) ≃ Fin k × β × Fin d)
    (hq : ∀ r, Function.Bijective (q r)) (hχ : ∀ r, Function.Injective (χ r)) :
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let J := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod (m^k)) ×
      (R₀ → JetIndex d (jetOrder m))) × (Fin (k*(⌈(X m)^3⌉₊*d)) → Fin (m^k))))
    let P := allowedLabels β (S : Set ((Fin k → Fin d) → ZMod (m^k)))
    let right := jetRight χ q full J (jetOrder m) (movingDirection β h₀) ζ P m
    let single := singleLetters (RetainedBox full m J) (Subtype P) left right
    let I := Subtype P × ((RetainedBox full m J × (R₀ → G)) × (R₀ → JetIndex d (jetOrder m)))
    ∀ (Z : SingleAlphabet R₀ d m → Matrix I I F), (∀ a, Z a = single a) →
    Q484.QuantTheta.LocalizedLetters θ D E target power K C S g direction τ I Z H (d^k*full.card) (m^k)
      (gridS k m) := by
  intro P₁ full J H P right single I Z hZ
  rw [funext hZ]
  exact (Q484.QuantTheta.localized_iff hD).mpr (model.localized hk S hindex idx hq hχ)

#print axioms LocalModel.localizedTheta
#print axioms LocalModel.localized
end Q484.CompareFull

