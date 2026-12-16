import Q484.Compression.StationError

namespace Q484.Smooth

variable {K α I : Type*} [CommRing K] [Fintype I] [DecidableEq I] {B δ : ℝ}

private theorem embeddedWord (τ : K →+* ℂ) (A : α → Matrix I I K)
    (w : List α) (i j : I) :
    τ ((w.map A).prod i j) = (w.map (fun l => (A l).map τ)).prod i j := by
  induction w generalizing i with
  | nil =>
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | cons l w ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, map_sum, map_mul,
      Matrix.map_apply, ih]

private theorem wordEntryBound (V : α → Matrix I I ℂ) (w : List α)
    (hb : 0 ≤ B) (h : ∀ l ∈ w, ∀ i j, ‖V l i j‖ ≤ B) (i j : I) :
    ‖(w.map V).prod i j‖ ≤ ((Fintype.card I : ℝ) * B + 1)^w.length := by
  induction w generalizing i with
  | nil =>
    by_cases he : i = j <;> simp [Matrix.one_apply, he]
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, List.length_cons, pow_succ']
    let c := ((Fintype.card I : ℝ) * B + 1)^w.length
    have hc : 0 ≤ c := by unfold c; positivity
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k : I, B * c := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul]
        exact mul_le_mul (h l (by simp) i k)
          (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) k) (norm_nonneg _) hb
      _ = (Fintype.card I : ℝ) * B * c := by simp [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hc

theorem wordApprox (τ : K →+* ℂ) (A : α → Matrix I I K) (V : α → Matrix I I ℂ)
    (w : List α) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (h : ∀ l ∈ w, ∀ i j, entryApprox B δ (τ (A l i j)) (V l i j)) (i j : I) :
    entryApprox (((Fintype.card I : ℝ) * B + 1)^w.length)
      ((Fintype.card I : ℝ)^w.length * (w.length + 1 : ℕ) * B^w.length * δ)
      (τ ((w.map A).prod i j)) ((w.map V).prod i j) := by
  rw [embeddedWord]
  have hb := zero_le_one.trans hB
  refine ⟨wordEntryBound _ w hb (fun l hl r s => (h l hl r s).1) i j,
    wordEntryBound V w hb (fun l hl r s => (h l hl r s).2.1) i j, ?_⟩
  have he := Compression.rounded_word_error
    (fun l : {l // l ∈ w} => (A l.val).map τ) (fun l => V l.val) B δ hB hδ
    (fun l => h l.val l.property) w.attach i j
  simpa using he

end Q484.Smooth
