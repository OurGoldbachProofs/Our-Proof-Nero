import Q484.ExtensionsFull.GenericTargets
import Q484.ExtensionsFull.GenericGrid
import Q484.Upper.TowerAlphabet
noncomputable section
namespace Q484.ExtensionsFull
open Q484.Upper
variable (η : ℝ)
variable {Pwide sharpδ : ℝ}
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

include hβ in
theorem boxSharpStageEta : ∀ (t₀ : T) (Z : Ξ → Matrix X₀ X₀ K₀) (Wmax : ℝ) (model : BoxWideFiber (Pwide := Pwide) (k := k) (m := m) (J := J) (J₀ := J₀)
    (G := G) r₀ Sg towerSign P₀ τ Z (fun l => boundedLetter m l.2) M₀ h B R tol Wmax)
    {n₀ n D₁ : ℕ} (A' : Matrix ι (Fin n₀) ℤ) (B' : Matrix (Fin n₀) ι ℤ)
    (enum : Fin n ≃ ι) {b : ℕ} (hsplit : B' * A' = 1) (hindex : Sg.index = m)
    (hfreq : FrequencyBudget Sg (ColumnMap N A').range b)
    (hw : 0 < n₀) (hN : N = m^k₁)
    (D' : Fin k₁ → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1)
    (a₀ C₁ z R₀ H : ℝ)
    (targets : GridSharpTargetsEta η m D₁ a₀ r₀ (globalFullTransform M₀ h) A' enum sharpδ)
    {b₁ H₁ v a : ℝ}
    (env : TowerEnvelope β N m J J₀ B R (Fintype.card X₀) D₁ R₀ z a₀ C₁ H sharpδ tol b₁ H₁ v a M₀ D' h)
    (hWmax : (m:ℝ) ≤ Pwide ∧ Wmax ≤ 2^(Pwide*R₀^z)),
    let D := Fin (Nat.card (Sg ⧸ ((Sg ⊓ (ColumnMap N A').range).comap Sg.subtype)))
    ∃ (q₀ : Fin n₀ → ℕ) (hq₀ : ∀ i, NeZero (N * q₀ i)),
    letI := hq₀
    ∃ (w : BoxInputs Ξ X₀ D ↥S₁ ((P₁ → ZMod N) × W₀) k m J (Sg ⊔ (ColumnMap N A').range).index N F₁ q₀) (err : ℕ),
    ∃ (lengths : Fin k₁ → ℕ) (widths : ↥F₁ → Fin n₀ → ℕ) (P : ℝ),
    q₀ = sideMultiplier (fun j => ‖fun t => A' (enum t) j‖) D₁ (2*a₀*k₁) η ∧
    (∀ l mask i p g, (w.x l mask i p g).natAbs ≤ ∏ t, lengths t) ∧
    (∀ p g j i, (w.Δ p g j i).natAbs ≤ widths j i) ∧
    (∀ t, (lengths t:ℝ) ≤ (m:ℝ)*(D₁:ℝ)^(2*a₀)*R₀^C₁) ∧
    (∀ j i, (widths j i:ℝ) ≤ ‖fun t => A' (enum t) i‖) ∧
    0 ≤ P ∧ (∀ p g j, j ∈ F₁ᶜ → ‖w.proper p g j‖ ≤ P) ∧
    (∀ p g x, (w.scalar p g x).re = 0) ∧
    P ≤ (2:ℝ)^(R₀^z) ∧
    w.L₀ ≤ 2^(m^4) ∧ (2:ℝ)^(-(m:ℝ)^4)/3 ≤ w.ε ∧
    w.a₁ ≤ 2^(m^4) ∧ w.b₁ ≤ 2^(m^4) ∧
    (∀ l T, w.letter l = Sum.inl T → ∀ i j, ‖T i j‖ ≤ 2^(Pwide*R₀^z)) ∧
    (∀ t l, boundedLetter m l → let j := (t,l)
      ∃ L E : Matrix X₀ X₀ ℂ, (Sum.elim (fun u => Z (t,Sum.inl u)) (fun v => Z (t,Sum.inr v)) l).map τ = w.U₀ j + L + E ∧
      L.rank ≤ err ∧ (∀ i y, ‖w.U₀ j i y‖ ≤ (2:ℝ)^(Pwide*R₀^(2*(z+1)+1))) ∧
      ∀ i y, ‖E i y‖ ≤ tol + tol) ∧ (err:ℝ)*R₀^3 ≤ Fintype.card X₀ := by
  intro t₀ Z Wmax model n₀ n D₁ A' B' enum b hsplit hindex hfreq hw hN D' hDM a₀ C₁ z R₀ H
    targets b₁ H₁ v a env hWmax
  let Z' := fun j : Ξ => Sum.elim (fun u => Z (j.1,Sum.inl u)) (fun v => Z (j.1,Sum.inr v)) j.2
  have he : Z' = Z := by
    funext j
    rcases j with ⟨t,u | v⟩ <;> rfl
  have out := boxSharpGridEta η (sharpδ := sharpδ) (k := k) (m := m) (J := J) (J₀ := J₀) (G := G) r₀ Sg towerSign P₀ τ Z
    (fun l => boundedLetter m l.2) M₀ h B R tol Wmax model A' B' enum hsplit hindex hfreq
    hw hN D' hDM a₀ C₁ z R₀ H targets env hWmax (fun (t : T) l => (t,l))
    (fun _ _ hl => hl) (t₀,Sum.inl 0) towerSign_bound
  rw [← he] at out
  exact out
end Q484.ExtensionsFull
