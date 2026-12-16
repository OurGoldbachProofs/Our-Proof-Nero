import Q484.MovingCompare.LocalLayout

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Q484.Compression Q484.Quant
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
attribute [local instance] LocalInput.finJ LocalInput.decJ LocalInput.finX LocalInput.decX
  LocalInput.finY LocalInput.decY

private theorem station_entry {L X : Type} [Fintype X] [DecidableEq X]
    (f : L → X → ℂ) (terms : List (ℂ × List L)) (x y : X) :
    station (fun l => Matrix.diagonal (f l)) terms x y =
      if x = y then (terms.map fun t => t.1 * (t.2.map fun l => f l x).prod).sum else 0 := by
  have prod (w : List L) :
      (w.map (fun l => Matrix.diagonal (f l))).prod x y =
      if x = y then (w.map fun l => f l x).prod else 0 := by
    induction w with
    | nil => simp [Matrix.one_apply]
    | cons a w ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.diagonal_mul, ih]
      split <;> simp
  unfold station
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, prod, ih]
    split <;> simp

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {s d : ℕ}
    {base : Entry s d → K} {model : Entry s d → ℂ} {precision : ℝ}
    (v : LocalInput τ g base model precision)

theorem LocalInput.diagPart_diagonal (a : v.S) :
    v.diagPart a = Matrix.diagonal (fun x => v.diagPart a x x) := by
  ext x y : 1
  by_cases h : x = y
  · subst y
    simp
  simp only [Matrix.diagonal_apply, if_neg h]
  unfold diagPart
  rw [station_entry, if_neg h]

theorem LocalInput.diagPart_equal (a : v.S) (x y : ∀ j, v.Y j)
    (h : ∀ l, (∏ j, v.f l j (x j)) = ∏ j, v.f l j (y j)) :
    v.diagPart a x x = v.diagPart a y y := by
  unfold diagPart
  simp only [station_entry, h]

variable {A k : ℕ} {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    [Nonempty I] (e : (∀ j, v.Y j) ≃ RoundState A I H)

theorem LocalInput.blocks_of_constant (hD : v.D ≤ 2^k)
    (h : ∀ a x i i' y, v.diagPart a (e.symm (x,i,y)) (e.symm (x,i,y)) =
      v.diagPart a (e.symm (x,i',y)) (e.symm (x,i',y))) :
    ∃ c : v.S → Fin A → Matrix H H ℂ,
      (∀ a, (v.diagPart a).submatrix e.symm e.symm = assignedBlocks (repeatedInput I (c a))) ∧
      ∀ a i x y, ‖c a i x y‖ ≤ 2^k := by
  let i₀ : I := Classical.choice inferInstance
  let c := fun a : v.S => fun x : Fin A =>
    (v.diagPart a).submatrix (fun y => e.symm (x,i₀,y)) (fun y => e.symm (x,i₀,y))
  refine ⟨c,?_,fun a i x y => (v.realization.2.1 a (e.symm (i,i₀,x)) (e.symm (i,i₀,y))).trans hD⟩
  intro a
  have off (u t : RoundState A I H) (hne : u ≠ t) :
      v.diagPart a (e.symm u) (e.symm t) = 0 := by
    rw [v.diagPart_diagonal a, Matrix.diagonal_apply,
      if_neg (show e.symm u ≠ e.symm t from fun he => hne (e.symm.injective he))]
  ext ⟨x,i,y⟩ ⟨x',i',y'⟩ : 1
  rw [Matrix.submatrix_apply, assignedBlocks, Matrix.of_apply]
  by_cases hx : x = x'
  · subst x'
    rw [if_pos rfl, repeatedInput]
    change v.diagPart a (e.symm (x,i,y)) (e.symm (x,i',y')) =
      (1 : Matrix I I ℂ) i i' * c a x y y'
    rw [Matrix.one_apply]
    by_cases hi : i = i'
    · subst i'
      rw [if_pos rfl, one_mul]
      by_cases hy : y = y'
      · subst y'
        exact h a x i i₀ y
      exact (off (x,i,y) (x,i,y') (by simp [hy])).trans
        (off (x,i₀,y) (x,i₀,y') (by simp [hy])).symm
    rw [if_neg hi, zero_mul]
    exact off (x,i,y) (x,i',y') (by simp [hi])
  rw [if_neg hx]
  exact off (x,i,y) (x',i',y') (by simp [hx])
theorem LocalInput.blocks_of_frequencies (hD : v.D ≤ 2^k)
    (h : ∀ l x i i' y, (∏ j, v.f l j (e.symm (x,i,y) j)) =
      ∏ j, v.f l j (e.symm (x,i',y) j)) :
    ∃ c : v.S → Fin A → Matrix H H ℂ,
      (∀ a, (v.diagPart a).submatrix e.symm e.symm = assignedBlocks (repeatedInput I (c a))) ∧
      ∀ a i x y, ‖c a i x y‖ ≤ 2^k :=
  v.blocks_of_constant e hD fun a x i i' y =>
    v.diagPart_equal a _ _ (fun l => h l x i i' y)

end
end Q484.MovingCompare

