import Q484.Corners.BoxInstallLattice
import Q484.Corners.BoxInstall
import Q484.Upper.BoxWideInstalledEntryHeight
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

theorem boxWideInstalledLetter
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
    (M : Fin n₀ → ℕ) (hM : ∀ g i, (A₀ g i).natAbs ≤ M i) :
    let b := matchingEquiv β Λ label W
    let t := installBoxBasis u b V A C D' hAV hVA dc cd hV hA cl dl
    let w := installBoxLattice t A₀ res s d
    ∀ l, (∀ i j, (d l i j).natAbs ≤ B) → (s l).natAbs ≤ 1 →
      (∀ mask i p g, (w.x l mask i p g).natAbs ≤ B ^ Fintype.card α) ∧
      (∀ p g j, ‖w.proper p g j‖ ≤ 1) ∧
      (∀ p g x, (w.scalar p g x).re = 0) ∧
      (∀ p g j i, (w.Δ p g j i).natAbs ≤ M i) ∧
      ∀ x y, ‖w.U₀ l x y‖ ≤ (2:ℝ)^(Pwide*R^(2*(z+1)+1)) := by
  intro b t w l hd hsign
  obtain ⟨hx,hp,hc,hδ⟩ := installed_box_lattice_bounds A₀ t res s d l B hB hd hsign M hM
  refine ⟨hx,hp,hc,hδ,?_⟩
  refine boxWideInstalledEntryHeight hwide u A₀ res s d Λ label V A hAV hVA hV hA C D' cd dc cl dl
    hR hz hv hb ha hletters hX uv ub ua hs hκ (Nat.cast_nonneg _) hB' (zero_le_one.trans hH)
    hH' hj hf l ?_ hc ?_ (fun p g j _ => (hp p g j).trans hH)
  · intro mask i p g
    simpa only [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] using
      (Nat.cast_le (α:=ℝ)).mpr (hx mask i p g)
  · intro p g j
    have bound₀ := lattice_grid_bound A₀ g (E₁ j) h (zero_le_one.trans hH) hh
    change ‖gridLabelB F₁ u.B₀ j (A₀ᵀ *ᵥ fullDelta ℤ g (E₁ j))‖ ≤ H
    unfold gridLabelB
    rw [hu]
    exact bound₀

end Q484.Upper


