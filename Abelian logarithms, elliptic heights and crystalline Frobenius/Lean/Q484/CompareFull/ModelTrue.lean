import Q484.CompareFull.LocalModelEval
import Q484.General.MovingGlobalMap
namespace Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false

theorem modelTrue {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    (left₀ : (Fin k × β) → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (h₀ : (Fin k → Fin d) → K)
    {F : Type} [NormedField F] (embed : K →+* F) (point : Vars → F)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hleft : ∀ r u i j, ‖embed (left₀ r u i j) -
      MvPolynomial.eval point (MvPolynomial.map embed (left r u i j))‖ ≤ ε)
    (hw : ∀ i, MvPolynomial.eval point (MvPolynomial.map embed (w i)) = embed (h₀ i))
    (l : SingleAlphabet (Fin k × β) d m) (a b : Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) :
    ‖embed (singleLetters (RetainedBox full m J) (Subtype P) left₀
      (jetRight χ q full J J₀ (movingDirection β h₀) ζ P m) l a b) -
      MvPolynomial.eval point (MvPolynomial.map embed
        (modelReplacement P full m J J₀ left w χ ζ q l a b))‖ ≤ ε := by
  cases l with
  | inl p =>
    simp only [singleLetters, Sum.elim_inl, fieldOriginalShift,
      modelReplacement, Matrix.of_apply]
    split_ifs
    · exact hleft _ _ _ _
    all_goals simpa using hε
  | inr t =>
    have ht : (fun i => MvPolynomial.eval₂Hom embed point (w i)) =
        (fun i => embed (h₀ i)) := by
      funext i
      change MvPolynomial.eval₂ embed point (w i) = _
      rw [MvPolynomial.eval₂_eq_eval_map, hw]
    have hm := movingDirection_map β w (MvPolynomial.eval₂Hom embed point)
    rw [ht] at hm
    have hn := movingDirection_map β h₀ embed
    have he := movingBlocks_eval₂ P full m J J₀
      (fun _ : UnitSign => Sum.inr (∅ : Finset (Fin k))) (fun c => c.val)
      (fun _ => 0) (movingDirection β w) χ ζ q t ∅ rfl embed point
      (movingDirection β h₀) (fun i j => congrFun (congrFun (hm.trans hn.symm) i) j)
    rw [← MvPolynomial.eval₂_eq_eval_map]
    have eq : MvPolynomial.eval₂ embed point
        (modelReplacement P full m J J₀ left w χ ζ q (.inr t) a b) =
        embed (singleLetters (RetainedBox full m J) (Subtype P) left₀
          (jetRight χ q full J J₀ (movingDirection β h₀) ζ P m) (.inr t) a b) :=
      congrFun (congrFun he a) b
    rwa [eq, sub_self, norm_zero]

#print axioms modelTrue
end
end Q484.CompareFull

