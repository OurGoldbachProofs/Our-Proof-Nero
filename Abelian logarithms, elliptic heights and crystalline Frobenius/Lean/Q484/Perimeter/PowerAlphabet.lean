import Q484.Perimeter.Scalar

namespace Q484.Perimeter.Scalar

open scoped Classical

variable {𝕜 : Type} [Field 𝕜] {S : Type} [Fintype S]

/-- A common word is the same as a common letter in each coordinate.
This also works for zero coordinates and for empty alphabets. -/
theorem diagonal_power (P : OrdinarySystem 𝕜 S) (I : Set S) (D : Type)
    [Fintype D] (n : ℕ) :
    P.value (fun i => i ∈ I → (Fin n → D)) (fullDiagonal I (Fin n → D)) =
      (P.value (fun i => i ∈ I → D) (fullDiagonal I D)) ^ n := by
  let f : ∀ i : S, (Fin n → i ∈ I → D) ≃ (i ∈ I → Fin n → D) :=
    fun _ => ⟨fun x h j => x j h, fun y j h => y h j, fun _ => rfl, fun _ => rfl⟩
  have he : (fun x : ∀ i : S, Fin n → i ∈ I → D =>
      fullDiagonal (𝕜 := 𝕜) I (Fin n → D) (fun i => f i (x i))) =
      siteProduct (d := fun _ : Fin n => fun i => i ∈ I → D)
        (fun _ => fullDiagonal I D) := by
    funext x
    unfold siteProduct fullDiagonal
    dsimp only [f, Equiv.coe_fn_mk]
    by_cases hc : ∀ j : Fin n, ∃ b : D, ∀ i (h : i ∈ I), x i j h = b
    · choose a ha using hc
      rw [ite_eq_left (show ∃ a : Fin n → D, ∀ i (h : i ∈ I), (fun j => x i j h) = a
        from ⟨a, fun i h => funext fun j => ha j i h⟩)]
      symm
      exact Finset.prod_eq_one fun j _ => ite_eq_left ⟨a j, ha j⟩
    · obtain ⟨j, hj⟩ := not_forall.mp hc
      have hn : ¬ ∃ a : Fin n → D, ∀ i (h : i ∈ I), (fun k => x i k h) = a := by
        rintro ⟨a, ha⟩
        exact hj ⟨a j, fun i h => congrFun (ha i h) j⟩
      rw [ite_eq_right hn]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  have hp := P.mult (Fin n) (fun _ i => i ∈ I → D) (fun _ => fullDiagonal I D)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  rw [← P.relabel (D := fun i => Fin n → i ∈ I → D)
    (E := fun i => i ∈ I → Fin n → D) f (fullDiagonal I (Fin n → D)), he]
  exact hp

end Q484.Perimeter.Scalar
