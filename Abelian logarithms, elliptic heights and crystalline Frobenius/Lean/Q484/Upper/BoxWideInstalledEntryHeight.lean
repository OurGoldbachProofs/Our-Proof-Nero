import Q484.Corners.BoxInstallLattice
import Q484.Corners.BoxInstall
import Q484.Upper.BoxWideRawCosetHeight
import Q484.Upper.BoxInstalledBasisHeight
import Q484.Corners.CommonBasis
noncomputable section
namespace Q484.Upper
open Q484.Corners
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β γ W Ξ X D : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D]
    {N n₀ k m J d₀ : ℕ} [NeZero N] {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]

local notation "S₁" => (allSelections α (β × γ))
local notation "P₁" => ↥((fullSelectionIndices α (β × γ))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))
local notation "E₁" => (collapsedEquiv P₁ (α → β))
local notation "G₁" => (α × (β × γ))

variable {Pwide : ℝ} (hwide : (m:ℝ) ≤ Pwide)
include hwide

variable (u : BoxInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q)
    (A₀ : Matrix (α → γ) (Fin n₀) ℤ) (res : D → (α → γ) → ZMod N) (s : Ξ → ℤ)
    (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ)

variable (Λ : Set ((α → γ) → ZMod N)) (label : u.Λ ≃ ↥Λ)
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W × I₁)

theorem boxWideInstalledEntryHeight
    (V : Matrix X Ω₁ ℂ) (A : Matrix Ω₁ X ℂ) (hAV : A * V = 1) (hVA : V * A = 1)
    {v a bound : ℝ} (hV : ∀ i j, ‖V i j‖ ≤ v) (hA : ∀ i j, ‖A i j‖ ≤ a)
    (C D' : Matrix Ω₁ Ω₁ ℂ) (cd : C * D' = 1) (dc : D' * C = 1)
    (cl : ∀ i j, ‖C i j‖ ≤ bound) (dl : ∀ i j, ‖D' i j‖ ≤ bound)
    {R z H B : ℝ} (hR : 12 ≤ R) (hz : 0 ≤ z) (hv : 0 ≤ v) (hb : 0 ≤ bound) (ha : 0 ≤ a)
    (hletters : ∀ l T, u.letter l = Sum.inl T → ∀ i j, ‖T i j‖ ≤ 2^(Pwide*R^z))
    (hX : (Fintype.card X : ℝ) ≤ 2^((m:ℝ)*R^z))
    (uv : v ≤ 2^((m:ℝ)*R^z)) (ub : bound ≤ 2^((m:ℝ)*R^z)) (ua : a ≤ 2^((m:ℝ)*R^z))
    (hs : (Fintype.card (P₁ ⊕ (α → β)) : ℝ) ≤ 2^(R^z))
    (hκ : (Fintype.card ↥S₁ : ℝ) ≤ 2^(R^z))
    (hB : 0 ≤ B) (hB' : B ≤ 2^(R^z)) (hH : 0 ≤ H) (hH' : H ≤ 2^(R^z))
    (hj : (J:ℝ) ≤ m*R^z) (hf : ((F₁).card:ℝ) ≤ R^z) :
    let b := matchingEquiv β Λ label W
    let t := installBoxBasis u b V A C D' hAV hVA dc cd hV hA cl dl
    let w := installBoxLattice t A₀ res s d
    ∀ l, (∀ mask i p g, ‖(w.x l mask i p g : ℂ)‖ ≤ B) →
      (∀ p g x, (w.scalar p g x).re = 0) →
      (∀ p g j, ‖gridLabelB F₁ w.B₀ j (w.Δ p g j)‖ ≤ H) →
      (∀ p g j, j ∈ F₁ᶜ → ‖w.proper p g j‖ ≤ H) →
      ∀ x y, ‖w.U₀ l x y‖ ≤ (2:ℝ)^(Pwide*R^(2*(z+1)+1)) := by
  intro b t w l hx hc hh hp
  have h₁ : 1 ≤ R := by linarith
  have hr := Real.rpow_le_rpow_of_exponent_le h₁ (show z ≤ z+1 by linarith)
  have hr' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hr
  have hm := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) m)
  have hw : 0 ≤ Pwide := (Nat.cast_nonneg m).trans hwide
  have hab := boxInstalledBasisHeight u b V A C D' hAV hVA dc cd hV hA cl dl
    (by linarith : 3 ≤ R) hv ha hb hX uv ua ub
  exact boxWideRawCosetHeight hwide w b l H B hB hx hc hh hp (R^(z+1)) R (z+1)
    (Real.one_le_rpow h₁ (by positivity)) hR rfl hH
    (hX.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hm)) hab.1 hab.2
    (hs.trans hr') (hκ.trans hr') (hB'.trans hr') (hH'.trans hr') (hj.trans hm) (hf.trans hr)
    (fun T ht i j => (hletters l T ht i j).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hr hw)))

end Q484.Upper

