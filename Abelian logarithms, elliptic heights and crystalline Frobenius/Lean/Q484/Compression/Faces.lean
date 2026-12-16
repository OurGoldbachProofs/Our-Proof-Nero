import Mathlib

/-! Signed translations and the exceptional columns in lines 695–715. -/
namespace Q484.Compression

variable {ι : Type*}

abbrev faceBox (n : ι → ℕ) := ∀ i, Fin (n i)

def crosses (n : ι → ℕ) (δ : ι → ℤ) (x : faceBox n) (i : ι) : Prop :=
  (x i).val + δ i < 0 ∨ (n i : ℤ) ≤ (x i).val + δ i

open scoped Classical in
noncomputable def crossingColumns [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (δ : ι → ℤ)
    (i : ι) : Finset (faceBox n) :=
  Finset.univ.filter (fun x => crosses n δ x i)

section
variable [Fintype ι] [DecidableEq ι]

/-- Store the distance to the crossed face, freeing the entire coordinate
for a second arbitrary index. This counts both signs without a factor two. -/
theorem crossing_count (n : ι → ℕ) (δ : ι → ℤ) (i : ι) (hi : 0 < n i) :
    (crossingColumns n δ i).card ≤
      (δ i).natAbs * Fintype.card (faceBox n) / n i := by
  classical
  let dist : ↥(crossingColumns n δ i) → Fin (δ i).natAbs := fun x =>
    ⟨if δ i < 0 then (x.val i).val else n i - 1 - (x.val i).val, by
      have hx : crosses n δ x.val i := (Finset.mem_filter.mp x.property).2
      unfold crosses at hx
      have hb := (x.val i).isLt
      split <;> omega⟩
  let encode : (↥(crossingColumns n δ i) × Fin (n i)) →
      Fin (δ i).natAbs × faceBox n :=
    fun p => (dist p.1, Function.update p.1.val i p.2)
  have inj : Function.Injective encode := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have hd : dist x = dist y := congrArg Prod.fst h
    have hu : Function.update x.val i a = Function.update y.val i b :=
      congrArg Prod.snd h
    apply Prod.ext
    · apply Subtype.ext
      change x.val = y.val
      funext j
      by_cases hj : j = i
      · subst j
        apply Fin.ext
        have he := congrArg Fin.val hd
        have hx := (x.val i).isLt
        have hy := (y.val i).isLt
        dsimp only [dist] at he
        by_cases hs : δ i < 0
        · simpa only [hs, ↓reduceIte] using he
        · simp only [hs, ↓reduceIte] at he
          omega
      · simpa only [Function.update_of_ne hj] using congrFun hu j
    · simpa only [Function.update_self] using congrFun hu i
  apply (Nat.le_div_iff_mul_le hi).mpr
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective encode inj

open scoped Classical in
noncomputable def paddedExceptions (n : ι → ℕ) (δ : ι → ℤ) (r : ℕ) :
    Finset (Fin r × faceBox n) :=
  Finset.univ.filter fun p => p.1.val + 1 = r ∨ ∃ i, crosses n δ p.2 i

/-- Charge a whole last rectangle, even if it happens to be complete. -/
theorem padded_face_count (n : ι → ℕ) (δ : ι → ℤ) (r : ℕ)
    (hn : ∀ i, 0 < n i) :
    (paddedExceptions n δ r).card ≤ Fintype.card (faceBox n) +
      r * ∑ i, ((δ i).natAbs * Fintype.card (faceBox n) / n i) := by
  classical
  let last := (Finset.univ : Finset (Fin r)).filter (fun j => j.val + 1 = r)
  have hl : last.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    apply Fin.ext
    omega
  let faces := Finset.univ.biUnion (crossingColumns n δ)
  have hf : faces.card ≤ ∑ i, ((δ i).natAbs * Fintype.card (faceBox n) / n i) := by
    exact Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun i _ => crossing_count n δ i (hn i))
  have hs : paddedExceptions n δ r ⊆
      (last ×ˢ (Finset.univ : Finset (faceBox n))) ∪
      ((Finset.univ : Finset (Fin r)) ×ˢ faces) := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with h | ⟨i, hi⟩
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩⟩)
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_product, Finset.card_product, Finset.card_univ,
    Finset.card_univ, Fintype.card_fin]
  exact Nat.add_le_add (by simpa using Nat.mul_le_mul_right (Fintype.card (faceBox n)) hl)
    (Nat.mul_le_mul_left r hf)

end
end Q484.Compression
