import Mathlib

namespace Q484.Spectral

/- Appendix B, lines 5146–5156. Translate the box by the all-ones
vector to use zero-based coordinates. Checks retain lattice labels. -/
variable {r : ℕ}

def checkAt (i : Fin r) {R : ℕ} (o : Fin r → Fin R) (j : Fin r) : ℕ :=
  (o j).val + if j = i then 1 else 0

def suppliedChecks (R : ℕ) (i : Fin r) : Finset (Fin r → ℕ) :=
  Finset.univ.image (checkAt i (R := R))

def reachedChecks (R : ℕ) (sites : Finset (Fin r)) : Finset (Fin r → ℕ) :=
  sites.biUnion (suppliedChecks R)

def freeChecks (R : ℕ) (sites : Finset (Fin r)) (i : Fin r) :=
  reachedChecks R sites \ suppliedChecks R i

theorem suppliedChecks_card (R : ℕ) (i : Fin r) :
    (suppliedChecks R i).card = R ^ r := by
  have hinj : Function.Injective (checkAt i (R := R)) := by
    intro a b h
    funext j
    exact Fin.ext (Nat.add_right_cancel (congrFun h j))
  unfold suppliedChecks
  rw [Finset.card_image_of_injective _ hinj]
  simp

private def outerFace (R : ℕ) (i : Fin r) : Finset (Fin r → ℕ) :=
  Finset.univ.image (fun o : ↥(Finset.univ.erase i) → Fin R =>
    fun j : Fin r => if h : j = i then R else
      (o ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩).val)

private theorem outerFace_card (R : ℕ) (i : Fin r) :
    (outerFace R i).card ≤ R ^ (r - 1) := by
  unfold outerFace
  refine Finset.card_image_le.trans ?_
  simp

theorem reachedChecks_card_le (R : ℕ) (sites : Finset (Fin r)) :
    (reachedChecks R sites).card ≤ R ^ r + sites.card * R ^ (r - 1) := by
  let box := Finset.univ.image (fun o : Fin r → Fin R => fun j => (o j).val)
  have hb : box.card ≤ R ^ r := by
    unfold box
    refine Finset.card_image_le.trans ?_
    simp
  have hsub : reachedChecks R sites ⊆ box ∪ sites.biUnion (outerFace R) := by
    intro y hy
    obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp h
    apply Finset.mem_union.mpr
    by_cases ht : (o i).val + 1 = R
    · right
      refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
      refine Finset.mem_image.mpr ⟨fun j => o j.val, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        simp [checkAt, ht]
      · simp [checkAt, hj]
    · left
      have hlt (j : Fin r) : checkAt i o j < R := by
        by_cases hj : j = i
        · subst j
          simpa [checkAt] using (lt_of_le_of_ne (Nat.succ_le_of_lt (o i).isLt) ht)
        · simp [checkAt, hj]
      exact Finset.mem_image.mpr ⟨fun j => ⟨_, hlt j⟩, Finset.mem_univ _, rfl⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hb ?_))
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ sites, R ^ (r - 1) :=
      Finset.sum_le_sum fun i _ => outerFace_card R i
    _ = _ := by simp

theorem freeChecks_card_le (R : ℕ) (sites : Finset (Fin r)) (i : Fin r)
    (hi : i ∈ sites) :
    (freeChecks R sites i).card ≤ r * R ^ (r - 1) := by
  have hs : suppliedChecks R i ⊆ reachedChecks R sites :=
    fun _ h => Finset.mem_biUnion.mpr ⟨i, hi, h⟩
  unfold freeChecks
  rw [Finset.card_sdiff_of_subset hs, suppliedChecks_card]
  have hc : sites.card ≤ r := by simpa using Finset.card_le_univ sites
  have hm := Nat.mul_le_mul_right (R ^ (r - 1)) hc
  have := reachedChecks_card_le R sites
  omega

theorem parallel_freeChecks_card_le (R : ℕ) (sites : Finset (Fin r)) (i : Fin r)
    (hi : i ∈ sites) :
    ((freeChecks R sites i) ×ˢ (Finset.univ : Finset (Fin (R ^ 3)))).card ≤
      r * R ^ (r + 2) := by
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  refine (Nat.mul_le_mul_right (R ^ 3) (freeChecks_card_le R sites i hi)).trans ?_
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [Nat.mul_assoc, ← pow_add, show r - 1 + 3 = r + 2 by omega]

end Q484.Spectral
