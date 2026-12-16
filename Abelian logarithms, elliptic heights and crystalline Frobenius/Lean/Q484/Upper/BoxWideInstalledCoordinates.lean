import Q484.Corners.BoxInstallLattice
import Q484.Corners.BoxInstall
import Q484.Upper.BoxWideInstalledLetter
import Q484.Upper.BoxInstalledCosetHeight
import Q484.Corners.BoxLatticeBounds
import Q484.Corners.LatticeGridBound
import Q484.Upper.BoxInstalledBasisHeight
import Q484.Corners.CommonBasis
noncomputable section
namespace Q484.Upper
open Q484.Corners Matrix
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

theorem boxWideInstalledCoordinates
    (V : Matrix X Ω₁ ℂ) (A : Matrix Ω₁ X ℂ) (hAV : A * V = 1) (hVA : V * A = 1)
    {v a bound : ℝ} (hV : ∀ i j, ‖V i j‖ ≤ v) (hA : ∀ i j, ‖A i j‖ ≤ a)
    (C D' : Matrix Ω₁ Ω₁ ℂ) (cd : C * D' = 1) (dc : D' * C = 1)
    (cl : ∀ i j, ‖C i j‖ ≤ bound) (dl : ∀ i j, ‖D' i j‖ ≤ bound)
    {R z H : ℝ} (hR : 12 ≤ R) (hz : 0 ≤ z) (hv : 0 ≤ v) (hb : 0 ≤ bound) (ha : 0 ≤ a)
    (hletters : ∀ l T, u.letter l = Sum.inl T → ∀ i j, ‖T i j‖ ≤ 2^(Pwide*R^z))
    (hX : (Fintype.card X : ℝ) ≤ 2^((m:ℝ)*R^z))
    (uv : v ≤ 2^((m:ℝ)*R^z)) (ub : bound ≤ 2^((m:ℝ)*R^z)) (ua : a ≤ 2^((m:ℝ)*R^z))
    (hs : (Fintype.card (P₁ ⊕ (α → β)) : ℝ) ≤ 2^(R^z))
    (hκ : (Fintype.card ↥S₁ : ℝ) ≤ 2^(R^z))
    (hH : 1 ≤ H) (hH' : H ≤ 2^(R^z))
    (hj : (J:ℝ) ≤ m*R^z) (hf : ((F₁).card:ℝ) ≤ R^z)
    (h : Fin n₀ → ℂ) (hu : ∀ j, u.B₀ j = h) (hh : ∀ g, ‖∑ i, (A₀ g i : ℂ) * h i‖ ≤ H)
    (B : ℕ) (hB : 1 ≤ B) (hB' : ((B^Fintype.card α:ℕ):ℝ) ≤ 2^(R^z))
    (M : Fin n₀ → ℕ) (hM : ∀ g i, (A₀ g i).natAbs ≤ M i)
    (hm : 4 ≤ m) (hpoly : (m:ℝ)*R^z ≤ ((m^3:ℕ):ℝ))
    (hl : u.L₀ ≤ 2^(m^4)) (he : (2:ℝ)^(-(m:ℝ)^4)/3 ≤ u.ε)
    (l₀ : Ξ) (hd : ∀ l i j, (d l i j).natAbs ≤ B) (hsign : ∀ l, (s l).natAbs ≤ 1)
    {K : Type} [Field K] (τ : K →+* ℂ) (Z : Ξ → Matrix X X K)
    (adm : Ξ → Prop) (r : ℕ) (hr : R ≤ r) (tol : ℝ) :
    let b := matchingEquiv β Λ label W
    let t := installBoxBasis u b V A C D' hAV hVA dc cd hV hA cl dl
    let w := installBoxLattice t A₀ res s d
    (∀ l, adm l → ∃ L E : Matrix X X ℂ, (Z l).map τ = w.U₀ l + L + E ∧
      L.rank ≤ Fintype.card X / r^3 ∧ ∀ i j, ‖E i j‖ ≤ tol) →
    (∀ l mask i p g, (w.x l mask i p g).natAbs ≤ B ^ Fintype.card α) ∧
    (∀ p g j i, (w.Δ p g j i).natAbs ≤ M i) ∧
    (∀ p g j, ‖w.proper p g j‖ ≤ 1) ∧
    (∀ p g x, (w.scalar p g x).re = 0) ∧
    w.L₀ ≤ 2^(m^4) ∧ (2:ℝ)^(-(m:ℝ)^4)/3 ≤ w.ε ∧
    w.a₁ ≤ 2^(m^4) ∧ w.b₁ ≤ 2^(m^4) ∧
    (∀ l, adm l → ∃ L E : Matrix X X ℂ, (Z l).map τ = w.U₀ l + L + E ∧
      L.rank ≤ Fintype.card X / r^3 ∧
      (∀ i j, ‖w.U₀ l i j‖ ≤ (2:ℝ)^(Pwide*R^(2*(z+1)+1))) ∧ ∀ i j, ‖E i j‖ ≤ tol) ∧
    ((Fintype.card X / r^3:ℕ):ℝ)*R^3 ≤ Fintype.card X ∧
    (∀ l T, w.letter l = Sum.inl T → ∀ i j, ‖T i j‖ ≤ 2^(Pwide*R^z)) := by
  intro b t w split
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hpoly
  rw [Real.rpow_natCast] at hpow
  obtain ⟨hl',he',ha',hb'⟩ := box_installed_coset_height u A₀ res s d Λ label V A hAV hVA hV hA
    C D' cd dc cl dl hm hv hb ha (hX.trans hpow) (uv.trans hpow) (ub.trans hpow) (ua.trans hpow) hl he
  have hletter := boxWideInstalledLetter hwide u A₀ res s d Λ label V A hAV hVA hV hA C D' cd dc cl dl
    hR hz hv hb ha hletters hX uv ub ua hs hκ hH hH' hj hf h hu hh B hB hB' M hM
  obtain ⟨_,hp,hc,hδ,_⟩ := hletter l₀ (hd l₀) (hsign l₀)
  refine ⟨fun l => (hletter l (hd l) (hsign l)).1,hδ,hp,hc,hl',he',ha',hb',?_,?_,hletters⟩
  · intro l hadm
    obtain ⟨L,E,eq,rank,err⟩ := split l hadm
    exact ⟨L,E,eq,rank,(hletter l (hd l) (hsign l)).2.2.2.2,err⟩
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ R) hr 3)
      (Nat.cast_nonneg (Fintype.card X / r^3))).trans ?_
    exact_mod_cast Nat.div_mul_le_self (Fintype.card X) (r^3)

end Q484.Upper
