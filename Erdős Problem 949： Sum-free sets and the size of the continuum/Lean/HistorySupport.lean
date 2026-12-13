import Mathlib

namespace E949.Restriction

variable {ι κ : Type} {E : Set ι} {S U : Set (ι → ℚ)} {p d : ι → ℚ}

def Supported (E : Set ι) (x : ι → ℚ) : Prop := ∀ i ∉ E, x i = 0

def Carried (E : Set ι) (S : Set (ι → ℚ)) : Prop := ∀ x ∈ S, Supported E x

/-- The last conjunct of E949.witness suffices to recover all the data
of a dangerous test, including its marked coordinate. -/
theorem recover (carried : Carried E S) (hd : d ∈ S)
    (tests : ∀ u ∈ U, p + u ∈ S)
    (support : ∀ i, (d i = 0 ∧ ∀ u ∈ U, (p + u) i = 0) ↔
      (p i = 0 ∧ ∀ u ∈ U, u i = 0)) :
    Supported E p ∧ Carried E U ∧ ∀ j, p j ≠ 0 → j ∈ E := by
  have vanish : ∀ i ∉ E, p i = 0 ∧ ∀ u ∈ U, u i = 0 := by
    intro i hi
    exact (support i).mp ⟨carried _ hd i hi, fun u hu => carried _ (tests u hu) i hi⟩
  refine ⟨fun i hi => (vanish i hi).1, fun u hu i hi => (vanish i hi).2 u hu, ?_⟩
  intro j hj
  by_contra h
  exact hj (vanish j h).1

/-- Copy maps need only vanish off their ranges and preserve values on them. -/
def Relabels (f : ι → κ) (send : (ι → ℚ) → (κ → ℚ)) : Prop :=
  (∀ x i, send x (f i) = x i) ∧
  (∀ x j, j ∉ Set.range f → send x j = 0)

theorem Relabels.support {f : ι → κ} {send : (ι → ℚ) → (κ → ℚ)}
    (h : Relabels f send) (hp : Supported E p) : Supported (f '' E) (send p) := by
  intro j hj
  by_cases hj' : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj'
    rw [h.1]
    exact hp i (fun hi => hj ⟨i,hi,rfl⟩)
  · exact h.2 p j hj'

theorem copy_support {f g : ι → κ} {left right : (ι → ℚ) → (κ → ℚ)}
    (hl : Relabels f left) (hr : Relabels g right) (carried : Carried E S) :
    Carried ((f '' E) ∪ (g '' E)) ((left '' S) ∪ (right '' S)) := by
  rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) j hj
  · exact hl.support (carried x hx) j (fun h => hj (Or.inl h))
  · exact hr.support (carried x hx) j (fun h => hj (Or.inr h))

theorem insert_support {f g : ι → κ} {left right : (ι → ℚ) → (κ → ℚ)}
    (hl : Relabels f left) (hr : Relabels g right) (carried : Carried E S)
    (hp : Supported E p) :
    Carried ((f '' E) ∪ (g '' E))
      (((left '' S) ∪ (right '' S)) ∪ {left p + right p, -(left p + right p)}) := by
  rintro x (hx|hx) j hj
  · exact copy_support hl hr carried x hx j hj
  · have a := hl.support hp j (fun h => hj (Or.inl h))
    have b := hr.support hp j (fun h => hj (Or.inr h))
    rcases hx with h|h
    · change x = left p + right p at h
      rw [h, Pi.add_apply, a, b, zero_add]
    · change x = -(left p + right p) at h
      rw [h, Pi.neg_apply, Pi.add_apply, a, b, zero_add, neg_zero]

/-- A high coordinate triggers the midpoint rule when every active
coordinate and pair of coordinates of the difference lie below it. -/
def Trigger (below : ι → ι → Prop) (pair : ι → ι → ι → Prop)
    (s t : ι → ℚ) : Prop :=
  ∃ j, s j ≠ 0 ∧ (∀ i, s i ≠ t i → below j i) ∧
    ∀ i k, s i ≠ t i → s k ≠ t k → i ≠ k → pair j i k

theorem restrict_trigger {below below' : ι → ι → Prop}
    {pair pair' : ι → ι → ι → Prop} {s t : ι → ℚ}
    (hs : Supported E s) (ht : Supported E t)
    (point : ∀ j ∈ E, ∀ i ∈ E, below j i → below' j i)
    (edge : ∀ j ∈ E, ∀ i ∈ E, ∀ k ∈ E, i ≠ k → pair j i k → pair' j i k)
    (h : Trigger below pair s t) : Trigger below' pair' s t := by
  have active : ∀ i, s i ≠ t i → i ∈ E := by
    intro i hi
    by_contra outside
    exact hi ((hs i outside).trans (ht i outside).symm)
  obtain ⟨j,hj,hb,hp⟩ := h
  have he : j ∈ E := by
    by_contra outside
    exact hj (hs j outside)
  exact ⟨j,hj,fun i hi => point j he i (active i hi) (hb i hi),
    fun i k hi hk hne => edge j he i (active i hi) k (active k hk) hne (hp i k hi hk hne)⟩

#print axioms recover
#print axioms insert_support
#print axioms restrict_trigger

end E949.Restriction
