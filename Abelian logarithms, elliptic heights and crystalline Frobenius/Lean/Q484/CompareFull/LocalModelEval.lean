import Q484.CompareFull.LocalModel
import Q484.General.MovingGlobal

namespace Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false

def modelReplacement {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N) : SingleAlphabet (Fin k × β) d m → Matrix (Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) (Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) (MvPolynomial Vars K) :=
  Sum.elim (fun p : (Fin k × β) × BoundedFrequency d m => Matrix.of fun x y : (Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) =>
    let a := originalEquiv (RetainedBox full m J) (Subtype P) (Fin k × β) G (JetIndex d J₀) x
    let b := originalEquiv (RetainedBox full m J) (Subtype P) (Fin k × β) G (JetIndex d J₀) y
    if a.1 = b.1 then
      if a.2.1 = b.2.1 then
        if ∀ j, j ≠ p.1 → a.2.2 j = b.2.2 j then
          left p.1 p.2 (a.2.2 p.1) (b.2.2 p.1) else 0
      else 0
    else 0)
    (movingBlocks P full m J J₀ (fun a : UnitSign => a.val) (movingDirection β w) χ ζ q)

theorem modelReplacement_eval {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    (y : Vars → K) (a : SingleAlphabet (Fin k × β) d m) :
    (modelReplacement P full m J J₀ left w χ ζ q a).map (MvPolynomial.eval y) =
      singleLetters (RetainedBox full m J) (Subtype P) (fun r u => (left r u).map (MvPolynomial.eval y))
        (jetRight χ q full J J₀ (movingDirection β (fun i => MvPolynomial.eval y (w i))) ζ P m) a := by
  cases a with
  | inl p =>
    ext x y' : 1
    simp only [modelReplacement, singleLetters, Sum.elim_inl, fieldOriginalShift,
      Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  | inr a =>
    have he := movingBlocks_eval P full m J J₀
      (fun _ : UnitSign => Sum.inr (∅ : Finset (Fin k))) (fun b => b.val)
      (fun _ => 0) (movingDirection β w) χ ζ q a ∅ rfl y
    have hw : (fun i j => MvPolynomial.eval y (movingDirection β w i j)) =
        (fun i j => movingDirection β (fun t => MvPolynomial.eval y (w t)) i j) := by
      funext i j
      exact congrArg (fun A => A i j) (movingDirection_map β w (MvPolynomial.eval y))
    rw [hw] at he
    exact he

#print axioms modelReplacement_eval
end
end Q484.CompareFull
