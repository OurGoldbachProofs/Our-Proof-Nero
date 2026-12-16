import Q484.Spectral.SweepMasks

namespace Q484.Spectral
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {C I : Type} [Fintype C] [Fintype I]

def sweepLocalWords (I : Type) [Fintype I] (p : Fin 3 → Fin (Fintype.card I + 1)) :
    Finset (I → Fin 3) :=
  univ.filter fun x => ∀ a, (univ.filter fun i => x i = a).card = (p a).val

theorem sweepFactor {M : Type*} [CommSemiring M] (l u : ℝ)
    (p : C → Fin 3 → Fin (Fintype.card I+1))
    (hp : p ∈ (sweepWords (I := I) l u).image sweepMultiplicity)
    (f : C → (I → Fin 3) → M) :
    (∑ w ∈ (sweepWords l u).filter (fun w => sweepMultiplicity w = p), ∏ c, f c (w c)) =
      ∏ c, ∑ x ∈ sweepLocalWords I (p c), f c x := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
  have h : ∀ w : C → I → Fin 3, (∀ c, w c ∈ sweepLocalWords I (sweepMultiplicity v c)) ↔
      w ∈ (sweepWords l u).filter (fun w => sweepMultiplicity w = sweepMultiplicity v) := by
    intro w
    constructor
    · intro hw
      have he : sweepMultiplicity w = sweepMultiplicity v :=
        funext fun c => funext fun a => Fin.ext ((mem_filter.mp (hw c)).2 a)
      apply mem_filter.mpr
      refine ⟨?_, he⟩
      unfold sweepWords at hv ⊢
      rw [mem_filter] at hv ⊢
      rw [he]
      exact ⟨mem_univ _, hv.2⟩
    · intro hw c
      rw [← (mem_filter.mp hw).2]
      exact mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩
  have hs : (sweepWords l u).filter (fun w => sweepMultiplicity w = sweepMultiplicity v) =
      univ.filter (fun w => ∀ c, w c ∈ sweepLocalWords I (sweepMultiplicity v c)) := by
    ext w
    rw [← h w, mem_filter, and_iff_right (mem_univ _)]
  rw [hs, sum_filter]
  simp only [sweepLocalWords, sum_filter, mem_filter, mem_univ, true_and]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  by_cases hw : ∀ c, ∀ a : Fin 3,
      (univ.filter fun i => w c i = a).card = (sweepMultiplicity v c a).val
  · rw [ite_eq_left hw]
    exact prod_congr rfl fun c _ => (ite_eq_left (hw c)).symm
  · rw [ite_eq_right hw]
    obtain ⟨c,hc⟩ := not_forall.mp hw
    exact (prod_eq_zero (mem_univ c) (ite_eq_right hc)).symm

def sweepLocalTerm (e : Fin n ≃ C × I) (E Z G : Fin n → ℝ) (c : C) (x : I → Fin 3) :=
  ∏ i, if x i = 1 then E (e.symm (c,i)) else
    if x i = 2 then G (e.symm (c,i)) else Z (e.symm (c,i))

theorem sweepTerm_cells (e : Fin n ≃ C × I) (E Z G : Fin n → ℝ) (w : C → I → Fin 3) :
    sweepTerm E Z G (wordMask e w 1) (wordMask e w 2) =
      ∏ c, sweepLocalTerm e E Z G c (w c) := by
  let a := fun j => w (e j).1 (e j).2
  let f := fun j => if a j = 1 then E j else if a j = 2 then G j else Z j
  have h : (wordMask e w 1)ᶜ \ wordMask e w 2 =
      (univ.filter fun j => a j ≠ 1).filter fun j => a j ≠ 2 := by
    ext j
    simp [wordMask, a]
  have h₂ : (univ.filter fun j => a j ≠ 1).filter (fun j => a j = 2) = wordMask e w 2 := by
    ext j
    simp only [wordMask, mem_filter, mem_univ, true_and, a]
    omega
  trans ∏ j, f j
  · unfold sweepTerm
    rw [← prod_filter_mul_prod_filter_not univ (fun j => a j = 1) f,
      ← prod_filter_mul_prod_filter_not (univ.filter fun j => a j ≠ 1) (fun j => a j = 2) f,
      h, h₂]
    congr 1
    · exact prod_congr rfl fun j hj => (ite_eq_left (mem_filter.mp hj).2).symm
    congr 1
    · apply prod_congr rfl
      intro j hj
      have hj' : a j = 2 := (mem_filter.mp hj).2
      simp [f, hj']
    · apply prod_congr rfl
      intro j hj
      simp [f, (mem_filter.mp hj).2, (mem_filter.mp (mem_filter.mp hj).1).2]
  · rw [← Equiv.prod_comp e.symm f, Fintype.prod_prod_type]
    simp [f, a, sweepLocalTerm]

theorem sweepKept_factor (e : Fin n ≃ C × I) (l u : ℝ) (E Z G : Fin n → ℝ) :
    sweepKept l u E Z G =
      ∑ p ∈ (sweepWords (C := C) (I := I) l u).image sweepMultiplicity,
        ∏ c, ∑ x ∈ sweepLocalWords I (p c), sweepLocalTerm e E Z G c x := by
  rw [sweepKept_words e, ← sweepProfileSum]
  refine sum_congr rfl fun p hp => ?_
  rw [← sweepFactor l u p hp (sweepLocalTerm e E Z G)]
  exact sum_congr rfl fun w _ => sweepTerm_cells e E Z G w

end
end Q484.Spectral
