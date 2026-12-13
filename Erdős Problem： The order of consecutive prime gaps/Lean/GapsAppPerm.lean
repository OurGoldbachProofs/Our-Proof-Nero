import GapsAppMain
import GapsFacWitness
open Filter Gaps
namespace GapsApp
variable {k : ℕ}

def comparisons (π : Equiv.Perm (Fin k)) (i j : Fin k) := π i < π j

theorem comparisons_injective : Function.Injective (comparisons (k := k)) := by
  classical
  intro π σ eq
  ext i
  have rank (τ : Equiv.Perm (Fin k)) :
      (Finset.univ.filter fun j => τ j < τ i).card = (τ i).val := by
    have h : (Finset.univ.filter fun j => τ j < τ i).image τ = Finset.Iio (τ i) := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2
      · intro hx
        exact Finset.mem_image.mpr ⟨τ.symm x,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,by simpa using Finset.mem_Iio.mp hx⟩, τ.apply_symm_apply x⟩
    rw [← Finset.card_image_of_injective _ τ.injective,h,Fin.card_Iio]
  rw [← rank π,← rank σ]
  congr 1
  ext j
  simpa [comparisons] using (congrFun (congrFun eq j) i).to_iff

def permOccurs (D : ℕ → ℕ) (k : ℕ) : Set (Equiv.Perm (Fin k)) :=
  {π | ∃ n : ℕ, HasOrder (fun i : Fin k => D (n+i.val)) π}

def permRecurrent (D : ℕ → ℕ) (k : ℕ) : Set (Equiv.Perm (Fin k)) :=
  {π | ∃ᶠ n : ℕ in atTop, HasOrder (fun i : Fin k => D (n+i.val)) π}

theorem window_iff {π : Equiv.Perm (Fin k)} {D : ℕ → ℕ} {n : ℕ} :
    HasOrder (fun i : Fin k => D (n+i.val)) π ↔
    good D k n ∧ pattern D k n = comparisons π := by
  constructor
  · intro h
    refine ⟨?_,funext fun i => funext fun j => propext (h i j)⟩
    intro i j hij
    apply π.injective
    exact le_antisymm (le_of_not_gt fun lt => (h j i).mpr lt |>.ne hij.symm)
      (le_of_not_gt fun lt => (h i j).mpr lt |>.ne hij)
  · rintro ⟨_,eq⟩ i j
    exact (congrFun (congrFun eq i) j).to_iff

theorem permOccurs_count (D : ℕ → ℕ) (k : ℕ) :
    (permOccurs D k).ncard = (occurs D k).ncard := by
  have eq : comparisons '' permOccurs D k = occurs D k := by
    ext p
    constructor
    · rintro ⟨π,⟨n,h⟩,rfl⟩
      exact ⟨n,window_iff.mp h⟩
    · rintro ⟨n,hn,rfl⟩
      obtain ⟨π,h⟩ := Fac.order_of_embedding _ hn
      exact ⟨π,⟨n,h⟩,(window_iff.mp h).2.symm⟩
  rw [← eq,Set.ncard_image_of_injective _ comparisons_injective]

theorem permRecurrent_count (D : ℕ → ℕ) (k : ℕ) :
    (permRecurrent D k).ncard = (recurrent D k).ncard := by
  have eq : comparisons '' permRecurrent D k = recurrent D k := by
    ext p
    constructor
    · rintro ⟨π,h,rfl⟩
      exact h.mono (fun _ h => window_iff.mp h)
    · intro h
      change ∃ᶠ n in atTop, good D k n ∧ pattern D k n = p at h
      obtain ⟨n,hn,rfl⟩ := h.exists
      obtain ⟨π,hπ⟩ := Fac.order_of_embedding _ hn
      have e := (window_iff.mp hπ).2
      exact ⟨π,h.mono (fun _ h => window_iff.mpr ⟨h.1,h.2.trans e⟩),e.symm⟩
  rw [← eq,Set.ncard_image_of_injective _ comparisons_injective]

theorem comparison_perm :
    (∀ D, Growth D → (∀ k, Dense (good D k)) → ∀ k,
      (if k = 2 then 2 else 1) ≤ (permRecurrent D k).ncard ∧
      (if k = 2 then 2 else 1) ≤ (permOccurs D k).ncard) ∧
    ∃ D, Growth D ∧ (∀ k, Dense (good D k)) ∧ ∀ k,
      (permRecurrent D k).ncard = (if k = 2 then 2 else 1) ∧
      (permOccurs D k).ncard = (if k = 2 then 2 else 1) := by
  simpa only [permOccurs_count,permRecurrent_count] using comparison

theorem strengthened_perm (k : ℕ) (hk : 0 < k) :
    (∀ D, Growth D → (∀ᶠ n in atTop, good D k n) →
      k ≤ (permRecurrent D k).ncard ∧ k ≤ (permOccurs D k).ncard) ∧
    ∃ D, Growth D ∧ (∀ l, ∀ᶠ n in atTop, good D l n) ∧
      (permRecurrent D k).ncard = k ∧ (permOccurs D k).ncard = k := by
  simpa only [permOccurs_count,permRecurrent_count] using strengthened k hk

#print axioms comparison_perm
#print axioms strengthened_perm
end GapsApp
