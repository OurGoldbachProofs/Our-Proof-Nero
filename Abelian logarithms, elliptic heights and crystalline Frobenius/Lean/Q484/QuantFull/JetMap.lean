import Q484.CompareFull.LocalModelEval

namespace Q484.QuantTheta
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.CompareFull
open MvPolynomial
open scoped Classical
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

private theorem subst_eval₂ {I V K F : Type} [CommRing K] [CommRing F]
    (w : I → MvPolynomial V K) (embed : K →+* F) (point : V → F)
    (p : MvPolynomial I K) :
    eval₂Hom embed (fun i => eval₂Hom embed point (w i)) p =
      eval₂Hom embed point (eval₂Hom C w p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, eval₂Hom_X', hf]

variable {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    (t : UnitSign)
    (a b : Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀)))

/-- Substitute the moving direction into the universal polynomial entry.
Equality at all field points suffices because the coefficient field is infinite. -/
theorem modelRight_subst :
    eval₂Hom C w (modelReplacement P full m J J₀ (fun _ _ => 0) X χ ζ q (.inr t) a b) =
      modelReplacement P full m J J₀ left w χ ζ q (.inr t) a b := by
  apply MvPolynomial.funext
  intro y
  let v := fun i => eval y (w i)
  have hcomp (p : MvPolynomial (Fin k → Fin d) K) :
      eval y (eval₂Hom C w p) = eval v p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf => simp only [map_mul, eval₂Hom_X', eval_X, hf, v]
  rw [hcomp]
  have h₁ := modelReplacement_eval P full m J J₀ (fun _ _ => 0) X χ ζ q v (.inr t)
  have h₂ := modelReplacement_eval P full m J J₀ left w χ ζ q y (.inr t)
  simp only [singleLetters, Sum.elim_inr, eval_X] at h₁ h₂
  exact congrFun (congrFun (h₁.trans h₂.symm) a) b

theorem modelRight_eval₂ {F : Type} [CommRing F] (embed : K →+* F) (point : Vars → F) :
    eval₂Hom embed (fun i => eval₂Hom embed point (w i))
      (modelReplacement P full m J J₀ (fun _ _ => 0) X χ ζ q (.inr t) a b) =
    eval₂Hom embed point (modelReplacement P full m J J₀ left w χ ζ q (.inr t) a b) := by
  rw [subst_eval₂ w embed point, modelRight_subst P full m J J₀ left w χ ζ q t a b]

end Q484.QuantTheta

