import Q484.Spectral.GaugeChain

namespace Q484.TraceFull
open Q484.Spectral
open scoped Classical

variable {I J K I' J' K' : Type}

noncomputable def pad (e : I ↪ I') (f : J ↪ J') (M : Matrix I J ℂ) : Matrix I' J' ℂ :=
  Matrix.of fun i j =>
    if hi : i ∈ Set.range e then
      if hj : j ∈ Set.range f then M hi.choose hj.choose else 0
    else 0

theorem pad_apply (e : I ↪ I') (f : J ↪ J') (M : Matrix I J ℂ) (i : I) (j : J) :
    pad e f M (e i) (f j) = M i j := by
  have hi : e i ∈ Set.range e := ⟨i, rfl⟩
  have hj : f j ∈ Set.range f := ⟨j, rfl⟩
  simp only [pad, Matrix.of_apply, dite_eq_left hi, dite_eq_left hj,
    e.injective hi.choose_spec, f.injective hj.choose_spec]

theorem pad_zero_left (e : I ↪ I') (f : J ↪ J') (M : Matrix I J ℂ)
    (i : I') (j : J') (hi : i ∉ Set.range e) : pad e f M i j = 0 := by
  simp only [pad, Matrix.of_apply, hi, ↓reduceDIte]

theorem pad_zero_right (e : I ↪ I') (f : J ↪ J') (M : Matrix I J ℂ)
    (i : I') (j : J') (hj : j ∉ Set.range f) : pad e f M i j = 0 := by
  by_cases hi : i ∈ Set.range e <;> simp only [pad, Matrix.of_apply, Matrix.add_apply, hi, hj, ↓reduceDIte, add_zero]

theorem pad_add (e : I ↪ I') (f : J ↪ J') (A B : Matrix I J ℂ) :
    pad e f (A+B) = pad e f A + pad e f B := by
  ext i j
  by_cases hi : i ∈ Set.range e <;> by_cases hj : j ∈ Set.range f <;>
    simp only [pad, Matrix.of_apply, Matrix.add_apply, hi, hj, ↓reduceDIte, add_zero]

theorem pad_mul [Fintype J] [Fintype J'] (e : I ↪ I') (f : J ↪ J') (g : K ↪ K')
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    pad e f A * pad f g B = pad e g (A * B) := by
  ext i k
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ Set.range e
  · by_cases hk : k ∈ Set.range g
    · obtain ⟨x,rfl⟩ := hi
      obtain ⟨y,rfl⟩ := hk
      rw [pad_apply, Matrix.mul_apply]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))
        (f := fun j => pad e f A (e x) j * pad f g B j (g y)) ?_]
      · simp only [Finset.sum_map, pad_apply]
      · intro j _ hj
        have h : j ∉ Set.range f := by
          rintro ⟨u,rfl⟩
          exact hj (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩)
        rw [pad_zero_right e f A _ _ h, zero_mul]
    · simp [pad_zero_right e g (A * B) i k hk, fun j => pad_zero_right f g B j k hk]
  · simp [pad_zero_left e g (A * B) i k hi, fun j => pad_zero_left e f A i j hi]

theorem pad_refl (M : Matrix I J ℂ) :
    pad (Function.Embedding.refl I) (Function.Embedding.refl J) M = M := by
  ext i j
  exact pad_apply (Function.Embedding.refl I) (Function.Embedding.refl J) M i j

/-- Multiply by the endpoint before inducting, so the empty chain needs no
surjectivity assumption on the state embedding. -/
theorem pad_chain [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
    (e : I ↪ I') (L : Matrix J I ℂ) (A : ℕ → Matrix I I ℂ) (R : Matrix I K ℂ) (n : ℕ) :
    pad (Function.Embedding.refl J) e L * gaugeProduct (fun i => pad e e (A i)) n *
      pad e (Function.Embedding.refl K) R = L * gaugeProduct A n * R := by
  have h : gaugeProduct (fun i => pad e e (A i)) n * pad e (Function.Embedding.refl K) R =
      pad e (Function.Embedding.refl K) (gaugeProduct A n * R) := by
    induction n with
    | zero => simp [gaugeProduct]
    | succ n ih =>
      rw [gaugeProduct, Matrix.mul_assoc, ih, pad_mul, gaugeProduct, Matrix.mul_assoc]
  rw [Matrix.mul_assoc, h, pad_mul, pad_refl, Matrix.mul_assoc]

variable {σ τ : Type}

noncomputable def padLabel (e : I ↪ I') (f : J ↪ J') (M : Matrix I J σ)
    (convert : σ → τ) (zero : τ) : Matrix I' J' τ :=
  Matrix.of fun i j =>
    if hi : i ∈ Set.range e then
      if hj : j ∈ Set.range f then convert (M hi.choose hj.choose) else zero
    else zero

theorem padLabel_map (e : I ↪ I') (f : J ↪ J') (M : Matrix I J σ)
    (convert : σ → τ) (zero : τ) (w : τ → ℂ) (hw : w zero = 0) :
    (padLabel e f M convert zero).map w = pad e f (M.map (w ∘ convert)) := by
  ext i j
  by_cases hi : i ∈ Set.range e <;> by_cases hj : j ∈ Set.range f <;>
    simp only [padLabel, pad, Matrix.of_apply, Matrix.map_apply, Function.comp_apply, hi, hj, ↓reduceDIte, hw]

end Q484.TraceFull

