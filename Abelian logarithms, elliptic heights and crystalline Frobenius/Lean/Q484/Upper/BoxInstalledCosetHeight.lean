import Q484.Corners.BoxInstallLattice
import Q484.Corners.BoxInstall
import Q484.Compression.CosetTriple
import Q484.Corners.CommonBasis
noncomputable section
namespace Q484.Corners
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

variable (u : BoxInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q)
    (A₀ : Matrix (α → γ) (Fin n₀) ℤ) (res : D → (α → γ) → ZMod N) (s : Ξ → ℤ)
    (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ)

variable (Λ : Set ((α → γ) → ZMod N)) (label : u.Λ ≃ ↥Λ)
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W × I₁)

theorem box_installed_coset_height
    (V : Matrix X Ω₁ ℂ) (A : Matrix Ω₁ X ℂ) (hAV : A * V = 1) (hVA : V * A = 1)
    {v a bound : ℝ} (hV : ∀ i j, ‖V i j‖ ≤ v) (hA : ∀ i j, ‖A i j‖ ≤ a)
    (C D' : Matrix Ω₁ Ω₁ ℂ) (cd : C * D' = 1) (dc : D' * C = 1)
    (cl : ∀ i j, ‖C i j‖ ≤ bound) (dl : ∀ i j, ‖D' i j‖ ≤ bound)
    (hm : 4 ≤ m) (hv : 0 ≤ v) (hb : 0 ≤ bound) (ha : 0 ≤ a)
    (hX : (Fintype.card X : ℝ) ≤ 2^(m^3))
    (uv : v ≤ 2^(m^3)) (ub : bound ≤ 2^(m^3)) (ua : a ≤ 2^(m^3))
    (hl : u.L₀ ≤ 2^(m^4)) (he : (2:ℝ)^(-(m:ℝ)^4)/3 ≤ u.ε) :
    let b := matchingEquiv β Λ label W
    let t := installBoxBasis u b V A C D' hAV hVA dc cd hV hA cl dl
    let w := installBoxLattice t A₀ res s d
    w.L₀ ≤ 2^(m^4) ∧ (2:ℝ)^(-(m:ℝ)^4)/3 ≤ w.ε ∧
      w.a₁ ≤ 2^(m^4) ∧ w.b₁ ≤ 2^(m^4) := by
  intro b t w
  have hdim := Matrix.rank_mul_le_left A V
  rw [hAV, Matrix.rank_one] at hdim
  have hΩ : (Fintype.card Ω₁ : ℝ) ≤ 2^(m^3) :=
    (Nat.cast_le.mpr (hdim.trans A.rank_le_card_width)).trans hX
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have h := coset_triple_endpoints Ω₁ hm' hv hb ha
    (by simpa only [← Nat.cast_pow, Real.rpow_natCast] using hΩ)
    (by simpa only [← Nat.cast_pow, Real.rpow_natCast] using uv)
    (by simpa only [← Nat.cast_pow, Real.rpow_natCast] using ub)
    (by simpa only [← Nat.cast_pow, Real.rpow_natCast] using ua)
  rw [← Nat.cast_pow, Real.rpow_natCast] at h
  exact ⟨hl, he, h⟩

end Q484.Corners
