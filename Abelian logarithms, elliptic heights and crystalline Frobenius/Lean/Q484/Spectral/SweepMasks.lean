import Q484.Spectral.SweepExpansion
import Q484.Spectral.SweepProfile

namespace Q484.Spectral
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {C I : Type} [Fintype C] [Fintype I]

def sweepWords (l u : ℝ) : Finset (C → I → Fin 3) :=
  univ.filter fun w =>
    (∑ c, ((sweepMultiplicity w c 1).val : ℝ)) ≤ l * (Fintype.card I * Fintype.card C : ℝ) ∧
    (∑ c, ((sweepMultiplicity w c 2).val : ℝ)) ≤ u * (Fintype.card I * Fintype.card C : ℝ)

variable (e : Fin n ≃ C × I)

omit [Fintype C] [Fintype I] in
def wordMask (w : C → I → Fin 3) (a : Fin 3) :=
  univ.filter fun j => w (e j).1 (e j).2 = a

omit [Fintype C] [Fintype I] in
def masksWord (A B : Finset (Fin n)) (c : C) (i : I) : Fin 3 :=
  if e.symm (c,i) ∈ A then 1 else if e.symm (c,i) ∈ B then 2 else 0

omit [Fintype C] [Fintype I] in
theorem wordMask_subset (w : C → I → Fin 3) : wordMask e w 2 ⊆ (wordMask e w 1)ᶜ := by
  intro j hj
  apply mem_compl.mpr
  intro h
  exact (by decide : (2 : Fin 3) ≠ 1) ((mem_filter.mp hj).2.symm.trans (mem_filter.mp h).2)

omit [Fintype C] [Fintype I] in
theorem wordMask_inverse (A B : Finset (Fin n)) (h : B ⊆ Aᶜ) :
    wordMask e (masksWord e A B) 1 = A ∧ wordMask e (masksWord e A B) 2 = B := by
  constructor <;> ext j <;> by_cases ha : j ∈ A
  all_goals
    first
    | have hb : j ∉ B := fun hj => mem_compl.mp (h hj) ha
      simp [wordMask, masksWord, ha, hb]
    | by_cases hb : j ∈ B <;> simp [wordMask, masksWord, ha, hb]

omit [Fintype C] [Fintype I] in
theorem masksWord_inverse (w : C → I → Fin 3) :
    masksWord e (wordMask e w 1) (wordMask e w 2) = w := by
  funext c i
  simp only [masksWord, wordMask, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
  split_ifs <;> omega

theorem wordMask_card (w : C → I → Fin 3) (a : Fin 3) :
    ((wordMask e w a).card : ℝ) = ∑ c, ((sweepMultiplicity w c a).val : ℝ) := by
  have h := Equiv.sum_comp e (fun p => if w p.1 p.2 = a then (1 : ℝ) else 0)
  rw [Fintype.sum_prod_type] at h
  simpa [wordMask, sweepMultiplicity, ← sum_filter] using h

theorem sweepWords_iff (w : C → I → Fin 3) (l u : ℝ) :
    w ∈ sweepWords l u ↔ ((wordMask e w 1).card : ℝ) ≤ l*n ∧
      ((wordMask e w 2).card : ℝ) ≤ u*n := by
  have hn : (n : ℝ) = (Fintype.card I * Fintype.card C : ℝ) := by
    have h := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_prod, mul_comm] at h
    exact_mod_cast h
  rw [wordMask_card, wordMask_card, hn]
  simp [sweepWords]

theorem sweepKept_words (l u : ℝ) (E Z G : Fin n → ℝ) :
    sweepKept l u E Z G =
      ∑ w ∈ sweepWords l u, sweepTerm E Z G (wordMask e w 1) (wordMask e w 2) := by
  unfold sweepKept
  rw [sum_sigma']
  refine sum_bij' (fun p _ => masksWord e p.1 p.2)
    (fun w _ => ⟨wordMask e w 1, wordMask e w 2⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨ha, hb⟩ := mem_sigma.mp hp
    obtain ⟨h₁,h₂⟩ := wordMask_inverse e p.1 p.2 (mem_powerset.mp (mem_filter.mp hb).1)
    rw [sweepWords_iff e, h₁, h₂]
    exact ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
  · intro w hw
    obtain ⟨ha,hb⟩ := (sweepWords_iff e w l u).mp hw
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ha⟩,
      mem_filter.mpr ⟨mem_powerset.mpr (wordMask_subset e w), hb⟩⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := wordMask_inverse e p.1 p.2
      (mem_powerset.mp (mem_filter.mp (mem_sigma.mp hp).2).1)
    simp only [h₁,h₂]
  · intro w _
    exact masksWord_inverse e w
  · intro p hp
    obtain ⟨h₁,h₂⟩ := wordMask_inverse e p.1 p.2
      (mem_powerset.mp (mem_filter.mp (mem_sigma.mp hp).2).1)
    simp only [h₁,h₂]

end
end Q484.Spectral
