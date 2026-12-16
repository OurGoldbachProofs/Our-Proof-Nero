import Q484.MovingCompare.ChainField
import Q484.MovingCompare.CostShift

namespace Q484.MovingCompare
open Q484.Upper Q484.Smooth

variable {K I T L S : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype T] [DecidableEq T]

private theorem reorderMul {A B : Type} (e : T ≃ I) (M : Matrix A I K)
    (N : Matrix I B K) (i : A) (j : B) :
    (M * N) i j = ∑ t, M i (e t) * N (e t) j := by
  rw [Matrix.mul_apply]
  exact (e.sum_comp (fun k => M i k * N k j)).symm

private theorem reorderWord (e : T ≃ I) (Z : L → Matrix I I K)
    (V : L → Matrix T T K) (h : ∀ l, (Z l).submatrix e e = V l) (w : List L) :
    (w.map Z).prod.submatrix e e = (w.map V).prod := by
  induction w with
  | nil =>
    ext i j : 1
    simp [Matrix.one_apply]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← h a, ← ih]
    ext i j : 1
    exact reorderMul e _ _ (e i) (e j)

private theorem reorderStation (e : T ≃ I) (Z : L → Matrix I I K)
    (V : L → Matrix T T K) (h : ∀ l, (Z l).submatrix e e = V l)
    (w : List (K × List L)) :
    (fieldStation Z w).submatrix e e = fieldStation V w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    unfold fieldStation at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [← ih, ← reorderWord e Z V h a.2]
    rfl

variable {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] {s d : ℕ}

set_option maxHeartbeats 1500000 in
theorem fieldArray_transport (e : (∀ j, X j) ≃ I)
    (Z : L → Matrix I I K) (U : L → ∀ j, Matrix (X j) (X j) K)
    (h : ∀ l x y, Z l (e x) (e y) = ∏ j, U l j (x j) (y j))
    (terms : S → List (K × List L)) (C : S → Matrix I I K)
    (word : (Fin s → Fin 2) → List S)
    (out : Matrix (ChainEnd s d) I K) (input : Matrix I (ChainEnd s d) K) :
    fieldArray Z terms C word out input =
      fieldArray (fun l => fieldProduct (U l)) terms (fun a => (C a).submatrix e e)
        word (out.submatrix id e) (input.submatrix e id) := by
  let V := fun l => fieldProduct (U l)
  have eq (l) : (Z l).submatrix e e = V l := Matrix.ext (h l)
  let A := (fun a => fieldStation Z (terms a)) + C
  let B := (fun a => fieldStation V (terms a)) + (fun a => (C a).submatrix e e)
  have hab (a) : (A a).submatrix e e = B a := by
    unfold A B
    simp only [Pi.add_apply]
    rw [← reorderStation e Z V eq (terms a)]
    rfl
  funext k
  let p := sliceIndex s d k
  let M := ((word p.1).map A).prod
  change (out * M * input) p.2.1 p.2.2 =
    (out.submatrix id e * ((word p.1).map B).prod * input.submatrix e id) p.2.1 p.2.2
  rw [← reorderWord e A B hab (word p.1), reorderMul e]
  conv_rhs => rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [reorderMul e out M]
  rfl

end Q484.MovingCompare

