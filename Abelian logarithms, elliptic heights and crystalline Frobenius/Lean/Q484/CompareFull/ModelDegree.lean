import Q484.General.MovingBlockDegree
import Q484.CompareFull.LocalModelEval
import Q484.General.MovingGlobal

namespace Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false

variable {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
local notation "R" => (Fin k × β)
local notation "Rows" => (Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀)))

theorem modelDirection_degree {D : ℕ} (hw : ∀ i, (w i).totalDegree ≤ D)
    (i : ↥(allSelections (Fin k) (β × Fin d)))
    (j : ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)) :
    (movingDirection β w i j).totalDegree ≤ D := by
  obtain ⟨x,rfl⟩ := (splitCornerEquiv (fullSelectionIndices (Fin k) (β × Fin d))).surjective i
  cases x <;> cases j <;>
    simp [movingDirection, expandMatrixRing, fullDirectionMatrixRing, Matrix.one_apply] <;>
    split <;> simp [hw]

theorem modelReplacement_degree {d₁ D : ℕ}
    (hleft : ∀ r u i j, (left r u i j).totalDegree ≤ d₁)
    (hw : ∀ i, (w i).totalDegree ≤ D)
    (hbudget : (J + full.card*(m-1))*D ≤ d₁)
    (a : SingleAlphabet R d m) (i j : Rows) :
    (modelReplacement P full m J J₀ left w χ ζ q a i j).totalDegree ≤ d₁ := by
  cases a with
  | inl p =>
    simp only [modelReplacement, Sum.elim_inl, Matrix.of_apply]
    split_ifs <;> simp [hleft]
  | inr a =>
    exact (movingBlocks_degree P full m J J₀ (fun b : UnitSign => b.val)
      (movingDirection β w) χ ζ q D (modelDirection_degree w hw) a i j).trans hbudget

theorem modelReplacement_degree_max {L D : ℕ}
    (hleft : ∀ r u i j, (left r u i j).totalDegree ≤ L)
    (hw : ∀ i, (w i).totalDegree ≤ D)
    (a : SingleAlphabet R d m) (i j : Rows) :
    (modelReplacement P full m J J₀ left w χ ζ q a i j).totalDegree ≤
      max L ((J + full.card*(m-1))*D) :=
  modelReplacement_degree P full m J J₀ left w χ ζ q
    (fun r u x y => (hleft r u x y).trans (le_max_left _ _)) hw (le_max_right _ _) a i j

#print axioms modelReplacement_degree
#print axioms modelReplacement_degree_max
end
end Q484.CompareFull

