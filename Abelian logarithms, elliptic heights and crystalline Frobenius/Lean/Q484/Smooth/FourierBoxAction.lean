import Q484.Upper.BoxAction
import Q484.Smooth.GlobalProper
noncomputable section
namespace Q484.Smooth
open Q484.Upper
open Q484.Corners
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option quotPrecheck false

theorem fourierProper_inverse {α : Type} [Fintype α] [DecidableEq α]
    (β : Type) [Fintype β] [DecidableEq β] [DecidableEq (α → β)] {d : ℕ}
    (m J : ℕ) (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ a, D' a * M₀ a = 1) :
    let F := collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ) (α → β)
    let C := retainedMatrix F m J (subEnd (globalProper (α → β) (fun t : α × β => M₀ t.1)))
    let D₂ := retainedMatrix F m J (subEnd (globalProper (α → β) (fun t : α × β => D' t.1)))
    C * D₂ = 1 ∧ D₂ * C = 1 := by
  intro F C D₂
  let A := fun t : α × β => M₀ t.1
  let B := fun t : α × β => D' t.1
  have hab : globalProper (α → β) A * globalProper (α → β) B = 1 := by
    rw [globalProper_inverse (α → β) A B (fun t => hDM t.1)]
    ext i j : 1
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have h : D₂ * C = 1 := retained_inverse F m J (globalProper (α → β) B)
    (globalProper (α → β) A) (globalProper_fixed (α → β) B)
    (globalProper_fixed (α → β) A) hab
  exact ⟨mul_eq_one_comm.mp h, h⟩

private theorem completeLetters {Ξ X Y I : Type} (letter : Ξ → X ⊕ Y)
    (admissible : Ξ → Prop) (support : I → I → Prop) {bound : ℝ} (hb : 0 ≤ bound)
    (good : Ξ → Matrix I I ℂ → Prop)
    (h : ∀ l, admissible l → ∀ u, letter l = Sum.inl u →
      ∃ a : Matrix I I ℂ, (∀ i j, a i j ≠ 0 → support i j) ∧
        (∀ i j, ‖a i j‖ ≤ bound) ∧ good l a) :
    ∃ mat : Ξ → Matrix I I ℂ, (∀ l i j, mat l i j ≠ 0 → support i j) ∧
      (∀ l i j, ‖mat l i j‖ ≤ bound) ∧
      ∀ l, admissible l → ∀ u, letter l = Sum.inl u → good l (mat l) := by
  have aux (l : Ξ) : ∃ a : Matrix I I ℂ, (∀ i j, a i j ≠ 0 → support i j) ∧
      (∀ i j, ‖a i j‖ ≤ bound) ∧ (admissible l → ∀ u, letter l = Sum.inl u → good l a) := by
    by_cases hl : admissible l ∧ ∃ u, letter l = Sum.inl u
    · obtain ⟨ha,u,hu⟩ := hl
      obtain ⟨a,hs,hn,hg⟩ := h l ha u hu
      exact ⟨a,hs,hn,fun _ _ _ => hg⟩
    · exact ⟨0,fun _ _ hij => (hij rfl).elim,fun _ _ => by simpa using hb,
        fun ha u hu => (hl ⟨ha,u,hu⟩).elim⟩
  choose mat hm using aux
  exact ⟨mat,fun l => (hm l).1,fun l => (hm l).2.1,fun l => (hm l).2.2⟩

variable {α β Ξ : Type} {d J₀ : ℕ} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)]
    {N k m J : ℕ} [NeZero N]

local notation "W₀" => (α × β → JetIndex d J₀)
local notation "P₁" => ↥((fullSelectionIndices α (β × (Fin d)))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))


variable (S : AddSubgroup ((α → (Fin d)) → ZMod N))
local notation "Λ" => (S : Set ((α → (Fin d)) → ZMod N))
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)

open Q484.Tensor

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
local notation "I₂" => (α × β → JetIndex d J₀ × G)
local notation "Ω₂" => (T₁ × Y₁ × I₂)

variable (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop) [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
local notation "X₀" => (Subtype P₀ × ((T₁ × (α × β → G)) × W₀))

theorem fourierBoxAction {K : Type} [Field K] (τ : K →+* ℂ) (Z : Ξ → Matrix X₀ X₀ K)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (admissible : Ξ → Prop)
    (χ : α × β → G → G →* Kˣ) (qG : α × β → G → Fin d → ZMod N)
    (hqG : ∀ r, Function.Bijective (qG r))
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (e : Fin k ≃ α × β × Fin d) (p : Subtype P₀ ≃ Y₁)
    (R B : ℕ) (bound tol : ℝ) (hbound : 0 ≤ bound)
    (h :
    let f := p.prodCongr (Equiv.refl ((T₁ × (α × β → G)) × W₀))
    let U := (globalBlocksC Y₁ (multiJointC T₁
      (fun a => simplexSampleU τ (χ a) J₀ (M₀ a.1) (qG a)))).submatrix f id
    ∀ l, admissible l → ∀ u, letter l = Sum.inl u →
    ∀ V₀ : Matrix Ω₂ X₀ ℂ, U * V₀ = 1 → V₀ * U = 1 →
    let C := Matrix.blockDiagonal (fun _ : Y₁ × I₂ =>
      retainedMatrix F₁ m J (subEnd (globalProper (α → β) (fun t : α × β => M₀ t.1))))
    let D₂ := Matrix.blockDiagonal (fun _ : Y₁ × I₂ =>
      retainedMatrix F₁ m J (subEnd (globalProper (α → β) (fun t : α × β => D' t.1))))
    let g := (Equiv.refl T₁).prodCongr ((Equiv.refl Y₁).prodCongr (jetBoxEquiv qG hqG e J₀))
    let V := (U * C).submatrix id g
    let A := (D₂ * V₀).submatrix g id
    ∃ mat : Matrix (W₀ × I₁) (W₀ × I₁) ℂ,
      (∀ i j, mat i j ≠ 0 → subboxOrigin e B i = subboxOrigin e B j) ∧
      (∀ i j, ‖mat i j‖ ≤ bound) ∧
      ∃ L E₀ : Matrix X₀ X₀ ℂ, (Z l).map τ - V * registerShift T₁
        (registerShift Y₁ mat) * A = L + E₀ ∧
        2 * R^3 * L.rank ≤ Fintype.card X₀ ∧ ∀ i j, ‖E₀ i j‖ ≤ tol) :
    BoxAction (m := m) (J := J) (J₀ := J₀) S P₀ τ Z letter admissible χ qG hqG M₀ D' e p R B bound tol := by
  unfold BoxAction
  intro f U V₀ hUV hVU C D₂ g V A
  refine completeLetters (I := W₀ × I₁) letter admissible
    (fun i j => subboxOrigin e B i = subboxOrigin e B j) hbound
    (fun l mat => ∃ L E₀ : Matrix X₀ X₀ ℂ, (Z l).map τ - V * registerShift T₁
        (registerShift Y₁ mat) * A = L + E₀ ∧
        2 * R^3 * L.rank ≤ Fintype.card X₀ ∧ ∀ i j, ‖E₀ i j‖ ≤ tol) ?_
  intro l ha u hu
  exact h l ha u hu V₀ hUV hVU

end Q484.Smooth
