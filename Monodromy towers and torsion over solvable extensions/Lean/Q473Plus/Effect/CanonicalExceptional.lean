import Q473Plus.Effect.CanonicalHeightForms
namespace Q473Plus.Effect
open Height
variable {K : Type*} [Field K] [AdmissibleAbsValues K]
    {I J N : Type*} [Finite I] [Finite J] [Finite N] {a : ℕ}

def negativeThreshold (c D : ℚ) : ℤ := -⌈c + D⌉ - 1

theorem negative_threshold_lt (c D : ℚ) (C disc : ℝ) (hc : C ≤ c) (hd : disc ≤ D) :
    (negativeThreshold c D : ℝ) < -C - disc := by
  have h := Int.le_ceil (c+D)
  have h' : (c : ℝ)+(D : ℝ) ≤ (⌈c+D⌉ : ℤ) := by exact_mod_cast h
  unfold negativeThreshold
  push_cast
  linarith

theorem canonical_exceptional {X : Type*} [TopologicalSpace X] [PreirreducibleSpace X]
    (rational : X → Prop) (aux : Set X) (ca : IsClosed aux) (na : auxᶜ.Nonempty)
    (H : X → I → K) (T : X → J → K) (P : X → N → K)
    (ha : 0 < a) (f : I × J → MvPolynomial N K) (deg : ∀ i, (f i).IsHomogeneous a)
    (presentation : ∀ x ∉ aux, rational x → H x ≠ 0 ∧ T x ≠ 0 ∧
      ∃ s : K, s ≠ 0 ∧ ∀ i j, (f (i,j)).eval (P x) = s * (H x i * T x j ^ a))
    (disc : ℝ) (c D : ℚ) (hc : Real.log (max (mulHeightBound f) 1) / (2*a) ≤ c)
    (hd : disc ≤ D)
    (E : Set X) (ce : IsClosed E) (ne : Eᶜ.Nonempty)
    (vojta : ∀ x ∉ E, rational x → logHeight (P x) - logHeight (T x) ≤
      (logHeight (P x) - logHeight (T x))/2 + disc + negativeThreshold c D) :
    IsClosed (aux ∪ E) ∧ (aux ∪ E)ᶜ.Nonempty ∧ {x | rational x} ⊆ aux ∪ E := by
  refine ⟨ca.union ce,?_,?_⟩
  · rw [Set.compl_union]
    exact nonempty_preirreducible_inter ca.isOpen_compl ce.isOpen_compl na ne
  intro x hx
  by_contra bad
  obtain ⟨h1,h2⟩ := not_or.mp bad
  obtain ⟨hh,ht,s,hs,ev⟩ := presentation x h1 hx
  have low := canonical_forms_lower (H x) (T x) (P x) hh ht ha f deg s hs ev
  have bound := negative_threshold_lt c D _ disc hc hd
  rw [show Real.log (max (mulHeightBound f) 1) / (2*a) =
    (Real.log (max (mulHeightBound f) 1) / a)/2 by ring] at bound
  rw [neg_div] at low
  linarith [vojta x h2 hx]
end Q473Plus.Effect
