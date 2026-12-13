import Mathlib

namespace E949.History

/-- none is the root, some false and some true are the two private branches. -/
def together (a b : Option Bool) : Prop := a = none ∨ b = none ∨ a = b

theorem shared_branch (a b k : Option Bool) (ha : together a k) (hb : together b k)
    (hk : ¬ together a b) : k = none := by
  unfold together at *
  grind

variable {ι ν σ : Type*}

/-- Below k, any two neighbours that are close must be adjacent, must not
    duplicate a source and must pass the source-dependent tests. -/
def Threshold (edge : ι → ι → Prop) (low : ι → ι → ι → Prop)
    (source : ι → σ) (allowed : σ → σ → σ → Prop) : Prop :=
  ∀ a b k, edge a k → edge b k → low a b k →
    edge a b ∧ (source a = source b → a = b) ∧ allowed (source a) (source b) (source k)

/-- One lemma for operation I (strong = False) and II (strong = True).
    In the pure graph use identity as the source map on initial coordinates,
    or a separate graph-only threshold when no source rules are wanted. -/
theorem threshold_copy {edge : ι → ι → Prop} {low : ι → ι → ι → Prop}
    {source : ι → σ} {allowed : σ → σ → σ → Prop}
    (old : Threshold edge low source allowed)
    (fold : ν → ι) (side : ν → Option Bool) (strong : Prop)
    (newLow : ν → ν → ν → Prop)
    (inj : ∀ a b, together (side a) (side b) → fold a = fold b → a = b)
    (cross : ∀ a b k, newLow a b k → (strong ∨ side k = none) →
      together (side a) (side b))
    (transfer : ∀ a b k, newLow a b k → together (side a) (side b) →
      (strong ∨ together (side a) (side k)) →
      (strong ∨ together (side b) (side k)) → low (fold a) (fold b) (fold k)) :
    Threshold (fun a b => edge (fold a) (fold b) ∧ (strong ∨ together (side a) (side b)))
      newLow (source ∘ fold) allowed := by
  intro a b k ha hb h
  have ab : together (side a) (side b) := by
    by_contra sep
    have weak : ¬ strong := fun hs => sep (cross a b k h (Or.inl hs))
    exact sep (cross a b k h (Or.inr (shared_branch _ _ _ (ha.2.resolve_left weak)
      (hb.2.resolve_left weak) sep)))
  obtain ⟨e, i, s⟩ := old _ _ _ ha.1 hb.1 (transfer a b k h ab ha.2 hb.2)
  exact ⟨⟨e, Or.inr ab⟩, fun he => inj a b ab (i he), s⟩

/-- A witness test point is indexed by its vector.  Outside the offsets,
    every test point is nonzero at every nonzero centre coordinate. -/
theorem centre_clique {edge : ι → ι → Prop} {low : ι → ι → ι → Prop}
    {source : ι → σ} {allowed : σ → σ → σ → Prop}
    (threshold : Threshold edge low source allowed)
    (p : ι → ℚ) (offset : Set ι) (k : ι)
    (tests : Set (ι → ℚ))
    (active : ∀ t ∈ tests, t k ≠ 0)
    (cover : ∀ i, p i ≠ 0 → ∃ t ∈ tests, t i ≠ 0)
    (common : ∀ i, p i ≠ 0 → i ∉ offset → ∀ t ∈ tests, t i ≠ 0)
    (bound : ∀ a ∈ offset, ∀ b ∈ offset, low a b k)
    (clique : ∀ t ∈ tests, ∀ a b, t a ≠ 0 → t b ≠ 0 → edge a b) :
    ∀ a b, p a ≠ 0 → p b ≠ 0 → edge a b := by
  intro a b ha hb
  obtain ⟨u, hu, hua⟩ := cover a ha
  obtain ⟨v, hv, hvb⟩ := cover b hb
  by_cases ao : a ∈ offset
  · by_cases bo : b ∈ offset
    · exact (threshold a b k (clique u hu a k hua (active u hu))
        (clique v hv b k hvb (active v hv)) (bound a ao b bo)).1
    · exact clique u hu a b hua (common b hb bo u hu)
  · exact clique v hv a b (common a ha ao v hv) hvb

/-- Pure tests cannot jointly recover a mixed centre.  The root case uses
    the A/B threshold, the other two cases use the active test coordinate. -/
theorem centre_pure {edge : ι → ι → Prop} {low : ι → ι → ι → Prop}
    {source : ι → σ} {allowed : σ → σ → σ → Prop}
    (threshold : Threshold edge low source allowed)
    (kind : σ → Option Bool)
    (forbid : ∀ a b k, allowed a b k → kind k = none → together (kind a) (kind b))
    (p : ι → ℚ) (offset : Set ι) (k : ι)
    (tests : Set (ι → ℚ))
    (active : ∀ t ∈ tests, t k ≠ 0)
    (cover : ∀ i, p i ≠ 0 → ∃ t ∈ tests, t i ≠ 0)
    (common : ∀ i, p i ≠ 0 → i ∉ offset → ∀ t ∈ tests, t i ≠ 0)
    (bound : ∀ a ∈ offset, ∀ b ∈ offset, low a b k)
    (clique : ∀ t ∈ tests, ∀ a b, t a ≠ 0 → t b ≠ 0 → edge a b)
    (pureTest : ∀ t ∈ tests, ∀ a b, t a ≠ 0 → t b ≠ 0 →
      together (kind (source a)) (kind (source b))) :
    ∀ a b, p a ≠ 0 → p b ≠ 0 → together (kind (source a)) (kind (source b)) := by
  intro a b ha hb
  obtain ⟨u, hu, hua⟩ := cover a ha
  obtain ⟨v, hv, hvb⟩ := cover b hb
  by_contra sep
  have root := shared_branch _ _ _ (pureTest u hu a k hua (active u hu))
    (pureTest v hv b k hvb (active v hv)) sep
  have ao : a ∈ offset := by
    by_contra h
    exact sep (pureTest v hv a b (common a ha h v hv) hvb)
  have bo : b ∈ offset := by
    by_contra h
    exact sep (pureTest u hu a b hua (common b hb h u hu))
  exact sep (forbid _ _ _ (threshold a b k (clique u hu a k hua (active u hu))
    (clique v hv b k hvb (active v hv)) (bound a ao b bo)).2.2 root)

#print axioms threshold_copy
#print axioms centre_clique
#print axioms centre_pure
end E949.History
