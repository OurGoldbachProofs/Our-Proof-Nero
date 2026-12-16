import Q484.ReceivingFull.TaylorDisc

namespace Q484.ReceivingFull
open Q484.Local MvPolynomial
noncomputable section

/-- The polynomial matrix is formed before the receiving embedding. Rows
may have different marking coordinates and columns may request different
jet coefficients. All entries share the same total truncation order. -/
theorem taylorDiscMatrix {n l : ℕ} {K F I : Type} [NormedField K] [CompleteSpace K]
    [Field F] (φ : F →+* K) (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (x : I → F) (v : Fin n → K) (coeff : I → I → (Fin l → ℕ) → F)
    (j : I → I → Fin l → ℕ) (original : Matrix I I K)
    (ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    {J : ℕ} (hj : ∀ i k, (∑ u, j i k u) ≤ J) {M δ P θ : ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hx : ∀ i, ‖φ (x i)‖ ≤ 1)
    (hv : ∀ i, ‖v i‖ ≤ θ * δ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hp : 0 ≤ P) (cost : M / δ ^ J ≤ (2 : ℝ) ^ (2 * P))
    (gauss : ∀ i k a, ‖φ (coeff i k a)‖ * δ ^ (∑ u, a u) ≤ M)
    (series : ∀ i k, HasSum (fun a => φ (coeff i k a) *
      (∏ u, (X u + C (discOffset h (φ (x i)) v u)) ^ a u).coeff
        (Finsupp.equivFunOnFinite.symm (j i k))) (original i k)) :
    let D := Matrix.of fun i k => discJet h (x i) (taylorOrder P θ) J (coeff i k) (j i k)
    ∀ i k, ‖(original - (D.map (MvPolynomial.map φ)).map (eval (discParameter v))) i k‖ ≤
      (2 : ℝ) ^ (-40 * (2 * P)) := by
  intro D i k
  simp only [Matrix.sub_apply, Matrix.map_apply, D, Matrix.of_apply, discJet_map]
  exact taylorDiscTail h (φ (x i)) v (φ ∘ coeff i k) (j i k) ultra (hj i k)
    hd hd1 (hx i) hv hθ hθ1 hp cost (gauss i k) (series i k)

end
end Q484.ReceivingFull
