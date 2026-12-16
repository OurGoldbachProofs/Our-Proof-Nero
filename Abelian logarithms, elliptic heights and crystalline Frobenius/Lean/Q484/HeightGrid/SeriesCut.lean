import Q484.HeightGrid.Contract
import Q484.HeightGrid.JetSeries

namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout MvPolynomial
variable {I J F K T : Type} [Field F] [NormedField K]

theorem MarkSeries.trunc_degree (S : MarkSeries I J F T) (c : I → F) (cut d : ℕ)
    (h : ∀ n ≤ cut, ∀ b ∈ S.terms n, (S.jet n b).totalDegree ≤ d) :
    (jetCut (S.layer c) cut).totalDegree ≤ cut + d := by
  exact jetCut_degree _ _ _ fun n hn =>
    markedCoordinate_degree n d (S.terms n) (S.jet n) c (S.index n) (h n hn)

theorem MarkSeries.trunc_error [CompleteSpace K] (S : MarkSeries I J F T) (c : I → F) (cut : ℕ)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (σ : F →+* K) (x : MarkParam I J → K)
    (B r : ℝ) (hB : 0 ≤ B) (hr : 0 ≤ r) (hr' : r < 1)
    (R : MarkParam I J → ℝ) (pos : ∀ j, 0 ≤ R j)
    (hx : ∀ j, ‖x (.inl j)‖ ≤ R (.inl j) * r)
    (hc : ∀ i, ‖σ (c i)‖ ≤ R (.inr i) * r)
    (hj : ∀ n, ∀ b ∈ S.terms n, ‖eval x (MvPolynomial.map σ (S.jet n b))‖ *
      ∏ j, R (S.index n b j) ≤ B) :
    let z := ∑' n, eval x (MvPolynomial.map σ (S.layer c n))
    ‖z - eval x (MvPolynomial.map σ (jetCut (S.layer c) cut))‖ ≤ B * r ^ (cut+1) ∧
      ‖z‖ ≤ B := by
  let φ := (eval x).comp (MvPolynomial.map σ)
  have bound (n : ℕ) : ‖φ (S.layer c n)‖ ≤ B * r^n :=
    markedCoordinate_gauss ultra n (S.terms n) (S.jet n) c (S.index n)
      σ x B r hB hr R pos hx hc (hj n)
  have conv : Summable (fun n => φ (S.layer c n)) :=
    ((summable_geometric_of_lt_one hr hr').mul_left B).of_norm_bounded bound
  exact jetCut_error ultra (S.layer c) φ cut B r hB hr hr'.le bound _ conv.hasSum

theorem original_bound [CharZero K] [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ) (original : Word I J r → K)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ w, ‖original w‖ ≤ B) :
    ‖∑ w, original w * pureCoordinates (2*r) (direction I J K) w‖ ≤ B := by
  generalize (Finset.univ : Finset (Word I J r)) = s
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert w s hw ih =>
    rw [Finset.sum_insert hw]
    refine (ultra _ _).trans (max_le ?_ ih)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (direction_norm r w)).trans (h w)

end Q484.HeightGrid


