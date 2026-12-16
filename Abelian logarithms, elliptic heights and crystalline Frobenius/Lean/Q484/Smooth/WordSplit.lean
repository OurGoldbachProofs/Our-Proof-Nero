import Q484.Compression.StationError
import Q484.Tensor.Rank

namespace Q484.Smooth

variable {K I S : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Keep the unbounded low-rank corrections in the model. Only the
two bounded products enter the entrywise estimate. -/
theorem wordSplit (σ : K →+* ℂ) (Z : S → Matrix I I K)
    (A L ε : S → Matrix I I ℂ) (w : List S) (B δ : ℝ)
    (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hs : ∀ s, (Z s).map σ = A s + L s + ε s)
    (ha : ∀ s i j, ‖A s i j‖ ≤ B)
    (hb : ∀ s i j, ‖A s i j + ε s i j‖ ≤ B)
    (he : ∀ s i j, ‖ε s i j‖ ≤ δ) :
    ∃ E : Matrix I I ℂ,
      (E - (w.map A).prod).rank ≤ (w.map fun s => (L s).rank).sum ∧
      ∀ i j, ‖σ ((w.map Z).prod i j) - E i j‖ ≤
        (Fintype.card I : ℝ)^w.length * (w.length + 1 : ℕ) * B^w.length * δ := by
  let U := fun s => (Z s).map σ
  let V := fun s => A s + ε s
  have hm (v : List S) : (v.map Z).prod.map σ = (v.map U).prod := by
    induction v with
    | nil =>
      ext i j
      simp [Matrix.one_apply, apply_ite σ]
    | cons s v ih =>
      simp only [List.map_cons, List.prod_cons, ← ih]
      ext i j
      simp [Matrix.mul_apply, U, map_sum, map_mul]
  have hUV (s : S) : U s - V s = L s := by
    unfold U V
    rw [hs]
    abel
  have happrox (s : S) (i j : I) : entryApprox B δ (V s i j) (A s i j) := by
    refine ⟨hb s i j, ha s i j, ?_⟩
    simpa [V] using he s i j
  refine ⟨(w.map U).prod - (w.map V).prod + (w.map A).prod, ?_, ?_⟩
  · rw [add_sub_cancel_right]
    simpa only [List.map_map, Function.comp_def, hUV] using
      Q484.Tensor.wordCorrectionRank (w.map fun s => (U s, V s))
  · intro i j
    change ‖((w.map Z).prod.map σ) i j - _‖ ≤ _
    rw [hm, Matrix.add_apply, Matrix.sub_apply]
    have hid (x y z : ℂ) : x - (x - y + z) = y - z := by abel
    rw [hid]
    exact Q484.Compression.rounded_word_error V A B δ hB hδ happrox w i j

end Q484.Smooth
