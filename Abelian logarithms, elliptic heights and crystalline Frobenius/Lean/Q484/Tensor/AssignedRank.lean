import Q484.Spectral.AssignedPolynomial
import Q484.Smooth.RankFactor
import Q484.Compression.BoundedSelection

namespace Q484.Tensor
open Q484.Spectral Q484.Compression Q484.Smooth

variable {s A ρ : ℕ} {I H Y S E : Type} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H] [Fintype Y] [DecidableEq Y]

theorem assignedRank (e : (Fin A × (I × H)) ≃ Y)
    (letter : Fin s → Fin 2 → S) (correction : S → Matrix Y Y ℂ)
    {B : ℝ} (hb : ∀ a x y, ‖correction a x y‖ ≤ B)
    (hr : ∀ i b, (correction (letter i b)).rank ≤ ρ) :
    ∃ (P : Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
      (Q : Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) ℂ),
    (∀ i b, P i b * Q i b = (correction (letter i b)).submatrix e e) ∧
    (∀ i b x k, ‖P i b x k‖ ≤ 1) ∧ (∀ i b k y, ‖Q i b k y‖ ≤ B) ∧
    (∀ i b, (P i b * Q i b).rank ≤ ρ) ∧
    ∀ (w w' : Fin s → Fin 2) (i : Fin s), w i = w' i →
      P i (w i) = P i (w' i) ∧ Q i (w i) = Q i (w' i) := by
  choose P Q he hp hq using fun i b =>
    boundedRankFactor ((correction (letter i b)).submatrix e e)
      ((Matrix.rank_submatrix_le _ _ _).trans (hr i b))
      (fun x y => hb (letter i b) (e x) (e y))
  refine ⟨P, Q, he, hp, hq, ?_, ?_⟩
  · intro i b
    rw [he]
    exact (Matrix.rank_submatrix_le _ _ _).trans (hr i b)
  · intro w w' i h
    simp [h]

private theorem assignedTransport {Z : Type} [Fintype Z] [DecidableEq Z]
    (e : Z ≃ Y) (L : Matrix E Y ℂ) (R : Matrix Y E ℂ)
    (M : S → Matrix Y Y ℂ) (w : List S) :
    L.submatrix id e * (w.map fun a => (M a).submatrix e e).prod * R.submatrix e id =
      L * (w.map M).prod * R := by
  have h (w : List S) :
      (w.map fun a => (M a).submatrix e e).prod * R.submatrix e id =
        ((w.map M).prod * R).submatrix e id := by
    induction w with
    | nil => simp
    | cons a w ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih]
      ext x y
      rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact e.sum_comp (fun j => M a (e x) j * ((w.map M).prod * R) j y)
  rw [Matrix.mul_assoc, h, Matrix.mul_assoc]
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact e.sum_comp (fun j => L x j * ((w.map M).prod * R) j y)

theorem assignedRankChain (e : (Fin A × (I × H)) ≃ Y)
    (letter : Fin s → Fin 2 → S) (main correction : S → Matrix Y Y ℂ)
    (c : Fin s → Fin 2 → Fin A → Matrix H H ℂ)
    (L : Matrix E Y ℂ) (R : Matrix Y E ℂ)
    {B : ℝ} (hb : ∀ a x y, ‖correction a x y‖ ≤ B)
    (hr : ∀ i b, (correction (letter i b)).rank ≤ ρ)
    (hm : ∀ i b, (main (letter i b)).submatrix e e = assignedBlocks (repeatedInput I (c i b))) :
    ∃ (P : Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
      (Q : Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) ℂ),
    (∀ i b x k, ‖P i b x k‖ ≤ 1) ∧ (∀ i b k y, ‖Q i b k y‖ ≤ B) ∧
    (∀ i b, (P i b * Q i b).rank ≤ ρ) ∧
    (∀ i b, P i b * Q i b = (correction (letter i b)).submatrix e e) ∧
    ∀ (w : Fin s → Fin 2) (order : List (Fin s)),
      L.submatrix id e * (order.map fun i =>
        assignedBlocks (repeatedInput I (c i (w i))) + P i (w i) * Q i (w i)).prod *
          R.submatrix e id =
        L * (order.map fun i => main (letter i (w i)) + correction (letter i (w i))).prod * R := by
  obtain ⟨P,Q,he,hp,hq,hρ,_⟩ := assignedRank e letter correction hb hr
  refine ⟨P,Q,hp,hq,hρ,he,?_⟩
  intro w order
  have h (i : Fin s) :
      assignedBlocks (repeatedInput I (c i (w i))) + P i (w i) * Q i (w i) =
        (main (letter i (w i)) + correction (letter i (w i))).submatrix e e := by
    rw [← hm, he]
    rfl
  simp only [h]
  exact assignedTransport e L R (fun i => main (letter i (w i)) + correction (letter i (w i))) order

section
variable {J L : Type} [Fintype J] [DecidableEq J]
    {X Z : J → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    [∀ j, Fintype (Z j)] [∀ j, DecidableEq (Z j)]

set_option maxHeartbeats 1800000 in
theorem boundedAssignedChain
    (B : L → ∀ j, Matrix (X j) (X j) ℂ)
    (d : L → ∀ j, Z j → ℂ) (r : L → J → ℕ)
    (U V : J → ℝ) (A₀ B₀ C D : ℝ)
    (h : ∀ j, ∃ i : Matrix (Z j) (X j) ℂ, ∃ p : Matrix (X j) (Z j) ℂ,
      p * i = 1 ∧ (∀ x y, ‖i x y‖ ≤ U j) ∧ (∀ x y, ‖p x y‖ ≤ V j) ∧
      ∀ l, (i * B l j * p - Matrix.diagonal (d l j)).rank ≤ r l j)
    (terms : S → List (ℂ × List L))
    (out : Matrix E (∀ j, X j) ℂ) (input : Matrix (∀ j, X j) E ℂ)
    (e : (Fin A × (I × H)) ≃ (∀ j, Z j)) (letter : Fin s → Fin 2 → S)
    (c : Fin s → Fin 2 → Fin A → Matrix H H ℂ) :
    let cost := fun l => ∑ j, r l j * ∏ k ∈ Finset.univ.erase j, Fintype.card (Z k)
    let original := fun a => station (fun l => piMatrix (B l)) (terms a)
    let main := fun a => station
      (fun l => Matrix.diagonal (fun y : ∀ j, Z j => ∏ j, d l j (y j))) (terms a)
    (∀ i b, ((terms (letter i b)).map fun t => if t.2.isEmpty then
        Fintype.card (∀ j, Z j) - Fintype.card (∀ j, X j) else 0).sum +
      ((terms (letter i b)).map fun t => (t.2.map cost).sum).sum ≤ ρ) →
    (∀ i b, (main (letter i b)).submatrix e e = assignedBlocks (repeatedInput I (c i b))) →
    (∀ a x, ‖out a x‖ ≤ A₀) → (∀ x a, ‖input x a‖ ≤ B₀) →
    (∀ a x y, ‖original a x y‖ ≤ C) → (∀ a x y, ‖main a x y‖ ≤ D) →
    ∃ (left : Matrix E (Fin A × (I × H)) ℂ) (right : Matrix (Fin A × (I × H)) E ℂ)
      (P : Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
      (Q : Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) ℂ),
    (∀ a y, ‖left a y‖ ≤ (∏ j, (Fintype.card (X j) : ℝ)) * (A₀ * ∏ j, V j)) ∧
    (∀ y a, ‖right y a‖ ≤ (∏ j, (Fintype.card (X j) : ℝ)) * ((∏ j, U j) * B₀)) ∧
    (∀ i b x k, ‖P i b x k‖ ≤ 1) ∧
    (∀ i b k y, ‖Q i b k y‖ ≤
      (Fintype.card (∀ j, X j) : ℝ)^2 * (∏ j, U j) * C * (∏ j, V j) + D) ∧
    (∀ i b, (P i b * Q i b).rank ≤ ρ) ∧
    ∀ (w : Fin s → Fin 2) (order : List (Fin s)),
      left * (order.map fun i =>
        assignedBlocks (repeatedInput I (c i (w i))) + P i (w i) * Q i (w i)).prod * right =
        out * (order.map fun i => original (letter i (w i))).prod * input := by
  intro cost original main hρ hm ho hi hc hd
  obtain ⟨left,right,correction,hl,hr,hb,hk,hw⟩ :=
    bounded_select_chain B d r U V A₀ B₀ C D h terms out input ho hi hc hd
  obtain ⟨P,Q,hp,hq,hk',_,he⟩ := assignedRankChain e letter main correction c left right
    hb (fun i b => (hk _).trans (hρ i b)) hm
  refine ⟨left.submatrix id e, right.submatrix e id, P, Q, fun a y => hl a (e y),
    fun y a => hr (e y) a, hp, hq, hk', ?_⟩
  intro w order
  rw [he w order]
  simpa only [List.map_map, Function.comp_def] using hw (order.map fun i => letter i (w i))

end
end Q484.Tensor
