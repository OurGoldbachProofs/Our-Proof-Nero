import Q484.Readout.NetworkDegree

namespace Q484.Criterion

open MvPolynomial Q484.Readout

/-- The natural-coefficient lift retains multiplicities of coinciding paths.
Evaluation at one counts all paths, even for repeated variables. -/
theorem networkPolynomial_mass {σ L P : Type} [Fintype L] [Fintype P] {t s : ℕ}
    (a : L → σ) (e₁ e₂ : L → Fin t → P → σ)
    (b₁ b₂ : L → Fin t → P → Fin s → σ) :
    let Q := networkPolynomial (fun l => X (a l)) (fun l j p => X (e₁ l j p))
      (fun l j p => X (e₂ l j p)) (fun l j p i => X (b₁ l j p i))
      (fun l j p i => X (b₂ l j p i))
    (∑ e ∈ Q.support, |(Q.coeff e : ℝ)|) ≤
      (Fintype.card L : ℝ) * (Fintype.card P : ℝ) ^ t := by
  classical
  intro Q
  let Q₀ : MvPolynomial σ ℕ := ∑ l, X (a l) * ∏ j : Fin t, ∑ p : P,
    X (e₁ l j p) * X (e₂ l j p) * ∏ i : Fin s, X (b₁ l j p i) * X (b₂ l j p i)
  have hmap : Q = MvPolynomial.map (Nat.castRingHom ℤ) Q₀ := by
    simp [Q, networkPolynomial, Q₀]
  have hpos (e : σ →₀ ℕ) : 0 ≤ (Q.coeff e : ℝ) := by
    rw [hmap, MvPolynomial.coeff_map]
    simp
  have hsum : (∑ e ∈ Q.support, Q.coeff e) =
      (Fintype.card L : ℤ) * (Fintype.card P : ℤ) ^ t := by
    calc
      _ = MvPolynomial.eval (fun _ : σ => (1 : ℤ)) Q := by
        rw [MvPolynomial.eval_eq]
        simp [Finsupp.prod]
      _ = _ := by simp [Q, networkPolynomial]
  calc
    _ = ∑ e ∈ Q.support, (Q.coeff e : ℝ) :=
      Finset.sum_congr rfl fun e _ => abs_of_nonneg (hpos e)
    _ ≤ _ := le_of_eq (by exact_mod_cast hsum)

end Q484.Criterion
