import Q484.Arch.GridJet
import Q484.Arch.JointHeight

namespace Q484.Arch

open MvPolynomial
variable {F I V Y : Type*} [Field F] [DecidableEq I] {d : ℕ}

noncomputable def polyGridJet (S : Finset (Fin d → ℕ))
    (a : I → (Fin d → ℕ) → MvPolynomial V F) :
    Matrix (I × ↥S) (I × ↥S) (MvPolynomial V F) :=
  Matrix.of fun y x => if y.1 = x.1 then
    (if x.2.val ≤ y.2.val then a x.1 (y.2.val - x.2.val) else 0) else 0

theorem polyGridJet_eval (S : Finset (Fin d → ℕ))
    (a : I → (Fin d → ℕ) → MvPolynomial V F) (τ : F →+* ℂ) (v : V → ℂ) :
    (polyGridJet S a).map (fun p => eval v (MvPolynomial.map τ p)) =
      gridJet S (fun x k => eval v (MvPolynomial.map τ (a x k))) := by
  ext y x
  simp only [Matrix.map_apply, polyGridJet, gridJet, jetMulMatrix, Matrix.of_apply]
  split_ifs <;> simp

theorem polyGridJet_block (S : Finset (Fin d → ℕ))
    (a : I → (Fin d → ℕ) → MvPolynomial V F)
    (e : V →₀ ℕ) (y x : I × ↥S) (h : y.1 ≠ x.1) :
    (polyGridJet S a).map (fun p => p.coeff e) y x = 0 := by
  simp [polyGridJet, h]

theorem polyGridJet_bound (S : Finset (Fin d → ℕ)) {J : ℕ}
    (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (a : I → (Fin d → ℕ) → MvPolynomial V F) (τ : F →+* ℂ)
    (x : I) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J → ∀ e, ‖τ ((a x k).coeff e)‖ ≤ B)
    (e : V →₀ ℕ) (m n : ↥S) :
    ‖τ ((polyGridJet S a).map (fun p => p.coeff e) (x,m) (x,n))‖ ≤ B := by
  simp only [Matrix.map_apply, polyGridJet, Matrix.of_apply, ite_true]
  split
  · exact ha _ ((Finset.sum_le_sum (fun i _ => Nat.sub_le (m.val i) (n.val i))).trans
      (hj m.val m.property)) e
  · simpa using hB

/-- Reindex before storing a shift, recover every coefficient in the
row enumeration used by the common right correction. -/
theorem polyGridJet_reindex (S : Finset (Fin d → ℕ))
    (a : I → (Fin d → ℕ) → MvPolynomial V F) (E : Y ≃ I × ↥S) (e : V →₀ ℕ) :
    (((polyGridJet S a).submatrix E E).map (fun p => p.coeff e)).submatrix E.symm E.symm =
      (polyGridJet S a).map (fun p => p.coeff e) := by
  ext y x
  simp

end Q484.Arch
