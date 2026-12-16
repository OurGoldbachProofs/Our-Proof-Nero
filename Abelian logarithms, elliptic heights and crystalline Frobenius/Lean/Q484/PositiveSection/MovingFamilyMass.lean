import Q484.Upper.PolyAssemblyArch

namespace Q484.PositiveSection
open Q484.Upper NumberField MvPolynomial

set_option maxHeartbeats 1800000 in
theorem movingFamilyMass {P Ξ R Y D A F V : Type} [Fintype R] [Nonempty R] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Field F] [NumberField F] [Fintype V]
    (left : Ξ → Bool) (key : Y → A) (row : Y → R → D)
    (U : P → Ξ × R → Matrix D D (MvPolynomial V F))
    (mask : Ξ → Matrix Y Y (MvPolynomial V F)) (n degree : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hd : ∀ v l, left l = true → ∀ r i j, (U v (l,r) i j).totalDegree ≤ degree)
    (hdm : ∀ l, left l = false → ∀ i j, (mask l i j).totalDegree ≤ degree)
    (hA : ∀ (τ : F →ₐ[ℚ] ℂ) v l, left l = true → ∀ r i j e, ‖τ ((U v (l,r) i j).coeff e)‖ ≤ B)
    (hm : ∀ (τ : F →ₐ[ℚ] ℂ) l, left l = false → ∀ i j e, ‖τ ((mask l i j).coeff e)‖ ≤ B) :
    let mass := max 1 (Fintype.card Y : ℝ) *
      (((Fintype.card R * degree : ℕ) : ℝ)+1)^Fintype.card V *
      max B ((((degree:ℝ)+1)^Fintype.card V * B)^Fintype.card R)
    let deg := n * (Fintype.card R * degree)
    ∀ v (L : List Ξ), L.length ≤ n → ∀ i j,
      let p := (L.map (fusedLetter left key row (U v) mask)).prod i j
      p.totalDegree ≤ deg ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤
        ((deg:ℝ)+1)^Fintype.card V * mass^n := by
  classical
  intro mass deg v L hL i j p
  let Z := fusedLetter left key row (U v) mask
  have hdeg (l : Ξ) (x y : Y) : (Z l x y).totalDegree ≤ Fintype.card R * degree := by
    cases he : left l with
    | false =>
      simp only [Z, fusedLetter, Matrix.of_apply, he, Bool.false_eq_true, if_false]
      exact (hdm l he x y).trans (Nat.le_mul_of_pos_left degree Fintype.card_pos)
    | true =>
      by_cases hk : key x = key y
      · simp only [Z, fusedLetter, Matrix.of_apply, he, if_true, if_pos hk]
        exact polyTensorDegree (fun r => U v (l,r) (row x r) (row y r))
          (fun r => hd v l he r (row x r) (row y r))
      · simp [Z, fusedLetter, he, hk]
  have hp : p.totalDegree ≤ deg :=
    (polyWordDegree Z L hdeg i j).trans (Nat.mul_le_mul_right _ hL)
  refine ⟨hp, ?_⟩
  intro τ
  have hmass : 1 ≤ mass := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (by simp; positivity)))
    (hB.trans (le_max_left _ _))
  have hc (m : V →₀ ℕ) : ‖τ (p.coeff m)‖ ≤ mass^L.length := by
    let w := InfinitePlace.mk τ.toRingHom
    have hletter (l : Ξ) (_ : l ∈ L) (x y : Y) (a : V →₀ ℕ) :
        ‖w.embedding ((Z l x y).coeff a)‖ ≤
          max B ((((degree:ℝ)+1)^Fintype.card V * B)^Fintype.card R) := by
      cases he : left l with
      | false =>
        simp only [Z, fusedLetter, Matrix.of_apply, he, Bool.false_eq_true, if_false]
        rw [InfinitePlace.norm_embedding_eq]
        exact (hm τ l he x y a).trans (le_max_left _ _)
      | true =>
        by_cases hk : key x = key y
        · simp only [Z, fusedLetter, Matrix.of_apply, he, if_true, if_pos hk]
          exact (polyTensorArch w (fun r => U v (l,r) (row x r) (row y r)) hB
            (fun r => hd v l he r (row x r) (row y r))
            (fun r e => by
              rw [InfinitePlace.norm_embedding_eq]
              exact hA τ v l he r (row x r) (row y r) e) a).trans (le_max_right _ _)
        · refine le_trans ?_ (le_max_left _ _)
          simpa [Z, fusedLetter, he, hk] using zero_le_one.trans hB
    have h := polyWordArch w Z L (D := Fintype.card R * degree)
      (hB.trans (le_max_left _ _)) (fun l _ => hdeg l) hletter i j m
    rw [InfinitePlace.norm_embedding_eq] at h
    exact h
  have hs : (p.support.card : ℝ) ≤ ((deg:ℝ)+1)^Fintype.card V := by
    exact_mod_cast Q484.Quant.supportCardBound p hp
  refine (Finset.sum_le_sum (s := p.support) (fun e _ => hc e)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul hs (pow_le_pow_right₀ hmass hL)
    (pow_nonneg (zero_le_one.trans hmass) _) (by positivity)

end Q484.PositiveSection
