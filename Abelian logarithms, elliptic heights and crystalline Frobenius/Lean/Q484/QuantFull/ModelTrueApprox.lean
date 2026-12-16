import Q484.CompareFull.ModelTrue
import Q484.QuantFull.ModelDen
import Q484.QuantFull.JetMap
import Q484.QuantFull.PairEval
import Q484.CompareFull.LocalModelEval
import Q484.General.MovingGlobalMap
namespace Q484.QuantTheta
open Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open scoped Classical NumberField
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false

theorem modelTrueApprox {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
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
    {F : Type} [NormedField F] [IsUltrametricDist F] (embed : K →+* F) (point : Vars → F)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hleft : ∀ r u i j, ‖embed (left₀ r u i j) -
      MvPolynomial.eval point (MvPolynomial.map embed (left r u i j))‖ ≤ ε)
    (hχ : ∀ r, Function.Injective (χ r)) (hζ : ζ^N = 1)
    (hint : ∀ a : 𝓞 K, ‖embed (algebraMap (𝓞 K) K a)‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h₀b : ∀ i, ‖embed (h₀ i)‖ ≤ 1)
    (hwb : ∀ i, ‖MvPolynomial.eval₂Hom embed point (w i)‖ ≤ 1)
    (hw : ∀ i, ‖embed (h₀ i) - MvPolynomial.eval₂Hom embed point (w i)‖ ≤ δ)
    (hden : let den := Fintype.card (Fin k × β → G) * (J + full.card*(m-1)).factorial
            0 < ‖(den : F)‖ ∧ ‖(den : F)‖⁻¹ * δ ≤ ε)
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
    let poly := modelReplacement P full m J J₀ (fun _ _ => 0) MvPolynomial.X χ ζ q (.inr t) a b
    have htrue := modelTrue P full m J J₀ (fun _ _ => 0) MvPolynomial.X χ ζ q
      (fun _ _ => 0) h₀ embed (fun i => embed (h₀ i)) (ε:=0) le_rfl
      (by intros; simp) (by intro i; simp) (.inr t) a b
    have heq := sub_eq_zero.mp (norm_le_zero_iff.mp htrue)
    rw [← MvPolynomial.eval₂_eq_eval_map] at heq
    rw [← MvPolynomial.eval₂_eq_eval_map]
    change ‖embed (jetRight χ q full J J₀ (movingDirection β h₀) ζ P m t a b) -
      MvPolynomial.eval₂Hom embed point (modelReplacement P full m J J₀ left w χ ζ q (.inr t) a b)‖ ≤ ε
    rw [← modelRight_eval₂ P full m J J₀ left w χ ζ q t a b embed point]
    change embed (jetRight χ q full J J₀ (movingDirection β h₀) ζ P m t a b) =
      MvPolynomial.eval₂Hom embed (fun i => embed (h₀ i)) poly at heq
    rw [heq]
    refine le_trans (PairRing.eval_sub_norm hδ (inv_nonneg.mpr hden.1.le) embed poly _ _
      ?_ h₀b hwb hw) hden.2
    intro l _
    exact local_clear_bound embed hint (modelRight_den P full m J J₀ χ ζ q hχ hζ t a b l) hden.1

#print axioms modelTrueApprox
end
end Q484.QuantTheta
