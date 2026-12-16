import Q484.Corners.InstallLattice
import Q484.Compression.AssembleCoset

noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Criterion Matrix
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {w : ℕ} (A : Matrix (α → γ) (Fin w) ℤ)

local notation "S₁" => (allSelections α (β × γ))
local notation "P₁" => ↥((fullSelectionIndices α (β × γ))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))
local notation "E₁" => (collapsedEquiv P₁ (α → β))

/-- A full atom selects at most one row, so the bound has no row-count factor. -/
theorem lattice_delta_bound (a : ↥S₁) (f : α → β) (i : Fin w) (M : ℕ)
    (hA : ∀ g, (A g i).natAbs ≤ M) :
    ((Aᵀ *ᵥ fullDelta ℤ a f) i).natAbs ≤ M := by
  change (∑ g, A g i * fullDelta ℤ a f g).natAbs ≤ M
  by_cases h : ∃ g, a = (fullPair f g).val
  · obtain ⟨g,hg⟩ := h
    rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
    · simpa [fullDelta, hg] using hA g
    · intro b _ hb
      have hn : a ≠ (fullPair f b).val := by
        intro he
        have heq : fullPair f b = fullPair f g := Subtype.ext (he.symm.trans hg)
        have hc := congrArg fullDirectionChoice heq
        rw [fullPair_choice, fullPair_choice] at hc
        exact hb (funext fun t => congrArg Prod.snd (congrFun hc t))
      simp [fullDelta, hn]
  · rw [Finset.sum_eq_zero (fun g _ => by simp [fullDelta, show a ≠ (fullPair f g).val
        from fun h' => h ⟨g,h'⟩])]
    simp

variable {W Ξ X D₀ : Type} [DecidableEq (α → β)]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype D₀] [DecidableEq D₀]
    {N k m J d₀ : ℕ} [NeZero N] {q : Fin w → ℕ} [∀ i, NeZero (N * q i)]
    (u : CosetInputs Ξ X D₀ ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q)
    (Λ : Set ((α → γ) → ZMod N)) (label : u.Λ ≃ ↥Λ)
    (D : Matrix (Fin w) (α → γ) ℤ) (res : D₀ → (α → γ) → ZMod N)
    (s : Ξ → ℤ) (d : Ξ → W × (Fin k → Fin N) → α × (β × γ) → ℤ)

theorem lattice_field_bounds
    (hx : u.x = fun l _ i (z : (P₁ → ZMod N) × W) a => s l * productWeight (d l (z.2,i)) a)
    (hδ : u.Δ = fun _ a j => Aᵀ *ᵥ fullDelta ℤ a (E₁ j))
    (hp : u.proper = fun _ a => Sum.elim (properDelta ℂ a) (fun _ : α → β => (0 : ℂ)))
    (hc : u.scalar = fun (z : (P₁ → ZMod N) × W) a (b : ↥F₁ → D₀) => Complex.log (ZMod.stdAddChar
      ((∑ y : P₁, properDelta (ZMod N) a y * z.1 y) +
       ∑ j : ↥F₁, ∑ g, fullDelta (ZMod N) a (E₁ j) g * res (b j) g)))

    (l : Ξ) (B : ℕ) (hB : 1 ≤ B)
    (hd : ∀ i j, (d l i j).natAbs ≤ B) (hs : (s l).natAbs ≤ 1)
    (M : Fin w → ℕ) (hA : ∀ g i, (A g i).natAbs ≤ M i) :
    (∀ mask i z a, (u.x l mask i z a).natAbs ≤ B ^ Fintype.card α) ∧
    (∀ z a j, ‖u.proper z a j‖ ≤ 1) ∧
    (∀ z a b, (u.scalar z a b).re = 0) ∧
    (∀ z a j i, (u.Δ z a j i).natAbs ≤ M i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro mask i z a
    rw [hx, Int.natAbs_mul]
    exact (Nat.mul_le_mul hs
      (productWeight_bound _ B hB (hd (z.2,i)) a)).trans (by simp)
  · intro z a j
    rw [hp]
    cases j with
    | inl y =>
      change ‖properDelta ℂ a y‖ ≤ 1
      unfold properDelta
      split <;> simp
    | inr f =>
      change ‖(0 : ℂ)‖ ≤ 1
      simp
  · intro z a b
    rw [hc, Complex.log_re, ZMod.stdAddChar_apply, Circle.norm_coe, Real.log_one]
  · intro z a j i
    rw [hδ]
    exact lattice_delta_bound A a (E₁ j) i (M i) (fun g => hA g i)

theorem lattice_bounds
    (hv : u.v₀ = fun _ t => ColumnMap N D (label t).val)
    (hx : u.x = fun l _ i (z : (P₁ → ZMod N) × W) a => s l * productWeight (d l (z.2,i)) a)
    (hδ : u.Δ = fun _ a j => Aᵀ *ᵥ fullDelta ℤ a (E₁ j))
    (hp : u.proper = fun _ a => Sum.elim (properDelta ℂ a) (fun _ : α → β => (0 : ℂ)))
    (hc : u.scalar = fun (z : (P₁ → ZMod N) × W) a (b : ↥F₁ → D₀) => Complex.log (ZMod.stdAddChar
      ((∑ y : P₁, properDelta (ZMod N) a y * z.1 y) +
       ∑ j : ↥F₁, ∑ g, fullDelta (ZMod N) a (E₁ j) g * res (b j) g)))

    (l : Ξ) (B : ℕ) (hB : 1 ≤ B)
    (hd : ∀ i j, (d l i j).natAbs ≤ B) (hs : (s l).natAbs ≤ 1)
    (M : Fin w → ℕ) (hA : ∀ g i, (A g i).natAbs ≤ M i) :
    (∀ mask i z a, (u.x l mask i z a).natAbs ≤ B ^ Fintype.card α) ∧
    (∀ z a j, ‖u.proper z a j‖ ≤ 1) ∧
    (∀ z a b, (u.scalar z a b).re = 0) ∧
    (∀ z a j i, (u.Δ z a j i).natAbs ≤ M i) ∧
    (∀ j t, ColumnMap N D (label t).val = u.rep j (u.e t).1 + (u.e t).2.val) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := lattice_field_bounds A u res s d hx hδ hp hc l B hB hd hs M hA
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  intro j t
  simpa only [hv] using u.he j t

theorem installed_lattice_bounds
    (l : Ξ) (B : ℕ) (hB : 1 ≤ B)
    (hd : ∀ i j, (d l i j).natAbs ≤ B) (hs : (s l).natAbs ≤ 1)
    (M : Fin w → ℕ) (hA : ∀ g i, (A g i).natAbs ≤ M i) :
    let v := installLattice u A res s d
    (∀ mask i z a, (v.x l mask i z a).natAbs ≤ B ^ Fintype.card α) ∧
    (∀ z a j, ‖v.proper z a j‖ ≤ 1) ∧
    (∀ z a b, (v.scalar z a b).re = 0) ∧
    (∀ z a j i, (v.Δ z a j i).natAbs ≤ M i) := by
  exact lattice_field_bounds A (installLattice u A res s d) res s d rfl rfl rfl rfl
    l B hB hd hs M hA

end Q484.Corners
