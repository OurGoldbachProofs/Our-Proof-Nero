import Q484.Crystal.TraceTransportMatrixSquare
import Q484.Crystal.Transport

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {g : DividedPowers D₀}
  {N p r : ℕ}

theorem TraceFrobAction.matrix_id_eq {W : WeierstrassCurve.Affine R} [W.IsElliptic]
    {a : ℕ} (P : TraceFrobAction g N W W a) (ha : a = 1) :
    P.matrix = 1 := by
  subst a
  exact P.matrix_id

set_option maxHeartbeats 2000000 in
theorem TraceFrobAction.matrix_iterate (A : ℕ → WeierstrassCurve.Affine R)
    [∀ j, (A j).IsElliptic]
    (P : ∀ j : ℕ, TraceFrobAction g N (A j) (A (j+1)) (p^r))
    (H : ∀ j : ℕ, TraceFrobAction g N (A 0) (A j) (p^(r*j))) (n : ℕ) :
    (H n).matrix = frobeniusProduct (fun j => (P j).matrix) n := by
  induction n with
  | zero =>
    rw [frobeniusProduct]
    exact (H 0).matrix_id_eq (by rw [Nat.mul_zero,pow_zero])
  | succ n ih =>
    have e := TraceFrobAction.matrix_comp_eq (p := p) (r := r*n) (s := r)
      (P n) (H n) (H (n+1)) rfl rfl (by rw [Nat.mul_succ])
    rw [e,ih,frobeniusProduct]

end Q484.Crystal
