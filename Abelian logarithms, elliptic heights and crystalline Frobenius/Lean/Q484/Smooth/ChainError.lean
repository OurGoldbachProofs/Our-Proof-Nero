import Q484.Smooth.PathBound

namespace Q484.Smooth

variable {I J : Type*} [Fintype I] [DecidableEq I]

def entryApprox (B δ : ℝ) (x y : ℂ) : Prop :=
  ‖x‖ ≤ B ∧ ‖y‖ ≤ B ∧ ‖x-y‖ ≤ δ

theorem entryApprox.mul {A B ε δ : ℝ} {x y z w : ℂ}
    (h : entryApprox A ε x y) (k : entryApprox B δ z w) :
    entryApprox (A*B) (A*δ + ε*B) (x*z) (y*w) := by
  have ha := (norm_nonneg _).trans h.1
  have he := (norm_nonneg _).trans h.2.2
  refine ⟨by rw [norm_mul]; exact mul_le_mul h.1 k.1 (norm_nonneg _) ha,
    by rw [norm_mul]; exact mul_le_mul h.2.1 k.2.1 (norm_nonneg _) ha, ?_⟩
  rw [show x*z-y*w=x*(z-w)+(x-y)*w by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul h.1 k.2.2 (norm_nonneg _) ha)
    (mul_le_mul h.2.2 k.2.1 (norm_nonneg _) he)

theorem entryApprox.sum {A ε : ℝ} {x y : I → ℂ}
    (h : ∀ i, entryApprox A ε (x i) (y i)) :
    entryApprox (Fintype.card I * A) (Fintype.card I * ε) (∑ i, x i) (∑ i, y i) := by
  have aux (f : I → ℂ) (B : ℝ) (hf : ∀ i, ‖f i‖ ≤ B) :
      ‖∑ i, f i‖ ≤ Fintype.card I * B := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun i => ‖f i‖)
      (g := fun _ => B) (fun i _ => hf i)
  refine ⟨aux x A (fun i => (h i).1), aux y A (fun i => (h i).2.1), ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact aux _ ε (fun i => (h i).2.2)

/-- Error of the whole rounded chain, with the terminal factor included. -/
theorem roundedChain (L M : List (Matrix I I ℂ)) (D E : Matrix I J ℂ)
    (B δ : ℝ) (h : List.Forall₂ (fun X Y => ∀ i j, entryApprox B δ (X i j) (Y i j)) L M)
    (hd : ∀ i j, entryApprox B δ (D i j) (E i j)) (i : I) (j : J) :
    entryApprox ((Fintype.card I : ℝ)^L.length * B^(L.length+1))
      ((Fintype.card I : ℝ)^L.length * (L.length+1 : ℕ) * B^L.length * δ)
      ((L.prod * D) i j) ((M.prod * E) i j) := by
  induction h generalizing i with
  | nil => simpa using hd i j
  | @cons X Y L M hxy _ ih =>
    rw [List.prod_cons, List.prod_cons, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_apply, Matrix.mul_apply]
    have hp := entryApprox.sum (fun a => (hxy i a).mul (ih a))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ]
    convert hp using 1 <;> push_cast <;> ring

end Q484.Smooth
