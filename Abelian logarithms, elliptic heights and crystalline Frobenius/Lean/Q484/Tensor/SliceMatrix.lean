import Q484.Smooth.KSlice

namespace Q484.Tensor
open MvPolynomial
variable {W Z I J F : Type} [Fintype I] [DecidableEq I]

def sliceMatrix [CommSemiring F] (ops : Z → Matrix I I F) (words : W → List Z)
    (out : Matrix J I F) (input : Matrix I J F) : Matrix (W × J) J F :=
  Matrix.of fun p j => (out * (((words p.1).map ops).prod * input)) p.2 j

theorem sliceMatrix_sliceK [Field F] (ops : Z → Matrix I I F) (words : W → List Z)
    (out : Matrix J I F) (input : Matrix I J F) (p : W × J) (j : J) :
    sliceMatrix ops words out input p j =
      Q484.Smooth.sliceK ops words out input (p.1, p.2, j) := by
  simp only [sliceMatrix, Matrix.of_apply, Q484.Smooth.sliceK, Matrix.mul_assoc]

private theorem slice_map_mul {A B G : Type} [CommSemiring F] [CommSemiring G]
    (f : F →+* G) (L : Matrix A I F) (R : Matrix I B F) :
    (L * R).map f = L.map f * R.map f := by
  ext i j : 1
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

theorem sliceMatrix_map {G : Type} [CommSemiring F] [CommSemiring G] (f : F →+* G)
    (ops : Z → Matrix I I F) (words : W → List Z)
    (out : Matrix J I F) (input : Matrix I J F) :
    (sliceMatrix ops words out input).map f =
      sliceMatrix (fun z => (ops z).map f) words (out.map f) (input.map f) := by
  have h (l : List Z) : (l.map ops).prod.map f =
      (l.map (fun z => (ops z).map f)).prod := by
    induction l with
    | nil =>
      ext i j : 1
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    | cons z l ih =>
      simp only [List.map_cons, List.prod_cons, slice_map_mul, ih]
  ext p j : 1
  change (out * (((words p.1).map ops).prod * input)).map f p.2 j = _
  rw [slice_map_mul, slice_map_mul, h]
  rfl

variable {X : Type} [CommSemiring F]

private theorem slice_mul_degree {A B : Type} {a b : ℕ}
    (L : Matrix A I (MvPolynomial X F)) (R : Matrix I B (MvPolynomial X F))
    (hl : ∀ i j, (L i j).totalDegree ≤ a) (hr : ∀ i j, (R i j).totalDegree ≤ b)
    (i : A) (j : B) : ((L * R) i j).totalDegree ≤ a + b := by
  rw [Matrix.mul_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hl i k) (hr k j))

theorem sliceMatrix_degree (ops : Z → Matrix I I (MvPolynomial X F)) (words : W → List Z)
    (out : Matrix J I (MvPolynomial X F)) (input : Matrix I J (MvPolynomial X F))
    {n d : ℕ} (hlen : ∀ w, (words w).length ≤ n)
    (hops : ∀ z i j, (ops z i j).totalDegree ≤ d)
    (hout : ∀ i j, (out i j).totalDegree ≤ d)
    (hin : ∀ i j, (input i j).totalDegree ≤ d) (p : W × J) (j : J) :
    (sliceMatrix ops words out input p j).totalDegree ≤ (n + 2) * d := by
  have h (l : List Z) : ∀ i k, ((l.map ops).prod i k).totalDegree ≤ l.length * d := by
    induction l with
    | nil =>
      intro i k
      by_cases hi : i = k <;> simp [Matrix.one_apply, hi]
    | cons z l ih =>
      intro i k
      rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_mul, one_mul, Nat.add_comm]
      exact slice_mul_degree _ _ (hops z) ih i k
  have hword := fun i k => (h (words p.1) i k).trans (Nat.mul_le_mul_right d (hlen p.1))
  rw [show (n + 2) * d = d + (n * d + d) by ring]
  exact slice_mul_degree out _ hout (slice_mul_degree _ input hword hin) p.2 j

theorem sliceMatrix_degree_const (ops : Z → Matrix I I (MvPolynomial X F))
    (words : W → List Z) (out : Matrix J I F) (input : Matrix I J F)
    {n d : ℕ} (hlen : ∀ w, (words w).length ≤ n)
    (hops : ∀ z i j, (ops z i j).totalDegree ≤ d) (p : W × J) (j : J) :
    (sliceMatrix ops words (out.map C) (input.map C) p j).totalDegree ≤ (n + 2) * d :=
  sliceMatrix_degree ops words _ _ hlen hops (by simp) (by simp) p j

end Q484.Tensor
