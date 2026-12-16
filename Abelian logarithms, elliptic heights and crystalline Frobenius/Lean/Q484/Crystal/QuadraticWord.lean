import Mathlib

namespace Q484.Crystal

universe u

private theorem signed_copies {G : Type u} [AddCommGroup G] (b : ℤ) (x : G) :
    (∑ _ : Fin b.natAbs, if decide (b < 0) then -x else x) = b • x := by
  cases b with
  | ofNat n => simp
  | negSucc n =>
    have hn : Int.negSucc n < 0 := by omega
    simp only [hn, decide_true, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_neg]
    have e : Int.negSucc n = -((Int.negSucc n).natAbs : ℤ) := by omega
    have aux (m : ℕ) : -(m • x) = -(m : ℤ) • x := by rw [neg_smul]; simp
    exact (aux _).trans (congrArg (fun m : ℤ => m • x) e.symm)

/-- A single signed word represents the quadratic relation uniformly
in the three inputs and in the ambient abelian group. -/
theorem quadratic_word (b c : ℤ) :
    ∃ n : ℕ, ∃ w : Fin n → (Fin 3 × Bool),
      ∀ {G : Type u} [AddCommGroup G] (x : Fin 3 → G),
        (∑ i, if (w i).2 then -x (w i).1 else x (w i).1) =
          x 2 + b • x 1 + c • x 0 := by
  let I := Unit ⊕ Fin b.natAbs ⊕ Fin c.natAbs
  let w : I → Fin 3 × Bool := Sum.elim (fun _ => (2,false))
    (Sum.elim (fun _ => (1,decide (b < 0))) (fun _ => (0,decide (c < 0))))
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, w ∘ e.symm, ?_⟩
  intro G inst x
  rw [show (∑ i, if ((w ∘ e.symm) i).2 then -x ((w ∘ e.symm) i).1
      else x ((w ∘ e.symm) i).1) =
      ∑ i : I, if (w i).2 then -x (w i).1 else x (w i).1 from
    e.symm.sum_comp (fun i => if (w i).2 then -x (w i).1 else x (w i).1)]
  unfold I w
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ _ : Unit, x 2) +
    ((∑ _ : Fin b.natAbs, if decide (b < 0) then -x 1 else x 1) +
      ∑ _ : Fin c.natAbs, if decide (c < 0) then -x 0 else x 0) = _
  rw [signed_copies b (x 1), signed_copies c (x 0)]
  simp [add_assoc]

end Q484.Crystal
