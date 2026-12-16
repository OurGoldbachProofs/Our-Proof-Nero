import Q484.FourierCut.Commute
import Q484.FourierCut.Smooth

namespace Q484.FourierCut
noncomputable section

variable {d : ℕ} {r : ℝ} {F : (Fin d → ℝ) → ℂ}

def axesAvg (r : ℝ) (q : ℕ) (l : List (Fin d)) (F : (Fin d → ℝ) → ℂ) :=
  l.foldr (fun i G => (axisAvg r i)^[q] G) F

@[simp] theorem axesAvg_nil (r : ℝ) (q : ℕ) (F : (Fin d → ℝ) → ℂ) :
    axesAvg r q [] F = F := rfl

theorem axesAvg_cons (r : ℝ) (q : ℕ) (i : Fin d) (l : List (Fin d))
    (F : (Fin d → ℝ) → ℂ) :
    axesAvg r q (i :: l) F = (axisAvg r i)^[q] (axesAvg r q l F) := rfl

theorem axisAvg_iter_continuous (r : ℝ) (i : Fin d) (q : ℕ) (hF : Continuous F) :
    Continuous ((axisAvg r i)^[q] F) := by
  induction q with
  | zero => exact hF
  | succ q ih =>
    rw [Function.iterate_succ_apply']
    exact axisAvg_continuous r i ih

theorem axesAvg_continuous (r : ℝ) (q : ℕ) (l : List (Fin d)) (hF : Continuous F) :
    Continuous (axesAvg r q l F) := by
  induction l with
  | nil => exact hF
  | cons i l ih => exact axisAvg_iter_continuous r i q ih

theorem axisAvg_iter_norm_le (hr : 0 < r) (i : Fin d) (q : ℕ) {B : ℝ}
    (hb : ∀ x, ‖F x‖ ≤ B) (x : Fin d → ℝ) : ‖(axisAvg r i)^[q] F x‖ ≤ B := by
  induction q generalizing x with
  | zero => exact hb x
  | succ q ih =>
    rw [Function.iterate_succ_apply']
    exact axisAvg_norm_le hr i ih x

theorem axesAvg_norm_le (hr : 0 < r) (q : ℕ) (l : List (Fin d)) {B : ℝ}
    (hb : ∀ x, ‖F x‖ ≤ B) (x : Fin d → ℝ) : ‖axesAvg r q l F x‖ ≤ B := by
  induction l generalizing x with
  | nil => exact hb x
  | cons i l ih => exact axisAvg_iter_norm_le hr i q ih x

private theorem axisAvg_comm_iter (hr : 0 < r) (i j : Fin d) (q : ℕ) (hF : Continuous F) :
    axisAvg r i ((axisAvg r j)^[q] F) = (axisAvg r j)^[q] (axisAvg r i F) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      axisAvg_comm hr i j (axisAvg_iter_continuous r j q hF), ih]

theorem axisAvg_iter_comm (hr : 0 < r) (i j : Fin d) (a b : ℕ) (hF : Continuous F) :
    (axisAvg r i)^[a] ((axisAvg r j)^[b] F) =
      (axisAvg r j)^[b] ((axisAvg r i)^[a] F) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      axisAvg_comm_iter hr i j b (axisAvg_iter_continuous r i a hF)]

theorem axesAvg_extract (hF : Continuous F) (hr : 0 < r) (q : ℕ)
    {l : List (Fin d)} {i : Fin d} (hi : i ∈ l) :
    ∃ u : List (Fin d), axesAvg r q l F = (axisAvg r i)^[q] (axesAvg r q u F) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with h | h
    · subst j
      exact ⟨l, rfl⟩
    · obtain ⟨u, hu⟩ := ih h
      refine ⟨j :: u, ?_⟩
      rw [axesAvg_cons, hu, axesAvg_cons]
      exact axisAvg_iter_comm hr j i q q (axesAvg_continuous r q u hF)

theorem axisAvg_iter_slice (r : ℝ) (i : Fin d) (q : ℕ) (F : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) :
    (fun t => (axisAvg r i)^[q] F (x + Pi.single i t)) =
      smooth r q (fun t => F (x + Pi.single i t)) := by
  unfold smooth
  induction q with
  | zero => rfl
  | succ q ih =>
    funext t
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, average_eq]
    have hadd (u : ℝ) :
        x + Pi.single i t + Pi.single i u = x + Pi.single i (t + u) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [add_assoc]
      · simp [Pi.single_eq_of_ne hj]
    unfold axisAvg
    simp only [hadd]

theorem axesAvg_slice (hF : Continuous F) (hr : 0 < r) (q : ℕ)
    {l : List (Fin d)} {i : Fin d} (hi : i ∈ l) (x : Fin d → ℝ) :
    ∃ u : List (Fin d), (fun t => axesAvg r q l F (x + Pi.single i t)) =
      smooth r q (fun t => axesAvg r q u F (x + Pi.single i t)) := by
  obtain ⟨u, hu⟩ := axesAvg_extract hF hr q hi
  refine ⟨u, ?_⟩
  rw [hu]
  exact axisAvg_iter_slice r i q _ x

end
end Q484.FourierCut

