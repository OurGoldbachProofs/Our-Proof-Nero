import Q484.Height.Jets

namespace Q484.HeightGrid
open MvPolynomial Filter
open scoped Topology
noncomputable section
variable {F V K : Type} [Field F] [NormedField K]

/-- Each layer retains the entire final jet, including its large parameters. -/
def jetCut (a : ℕ → MvPolynomial V F) (cut : ℕ) :=
  ∑ h ∈ Finset.range (cut + 1), a h

theorem jetCut_degree (a : ℕ → MvPolynomial V F) (cut d : ℕ)
    (hd : ∀ h ≤ cut, (a h).totalDegree ≤ h + d) :
    (jetCut a cut).totalDegree ≤ cut + d := by
  unfold jetCut
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun h hh => ?_)
  have he := Nat.le_of_lt_succ (Finset.mem_range.mp hh)
  exact (hd h he).trans (Nat.add_le_add_right he _)

theorem jetCut_error (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (a : ℕ → MvPolynomial V F) (φ : MvPolynomial V F →+* K)
    (cut : ℕ) (B r : ℝ) (hB : 0 ≤ B) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (coeff : ∀ h, ‖φ (a h)‖ ≤ B * r ^ h)
    (z : K) (series : HasSum (fun h => φ (a h)) z) :
    ‖z - φ (jetCut a cut)‖ ≤ B * r ^ (cut + 1) ∧ ‖z‖ ≤ B := by
  have bound (n : ℕ) :
      ‖(∑ h ∈ Finset.range (cut + 1 + n), φ (a h)) - φ (jetCut a cut)‖ ≤
        B * r ^ (cut + 1) := by
    induction n with
    | zero =>
      simp only [Nat.add_zero, jetCut, map_sum, sub_self, norm_zero]
      positivity
    | succ n ih =>
      rw [← Nat.add_assoc, Finset.sum_range_succ, add_sub_right_comm]
      exact (ultra _ _).trans (max_le ih ((coeff _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr' (Nat.le_add_right _ _)) hB)))
  have ht : Tendsto (fun n : ℕ => cut + 1 + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n (cut + 1)) tendsto_id
  refine ⟨le_of_tendsto (((series.tendsto_sum_nat.comp ht).sub_const
    (φ (jetCut a cut))).norm) (Eventually.of_forall bound), ?_⟩
  apply le_of_tendsto series.tendsto_sum_nat.norm
  apply Eventually.of_forall
  intro n
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (ultra _ _).trans (max_le ih ((coeff n).trans
      (mul_le_of_le_one_right hB (pow_le_one₀ hr hr'))))

end
end Q484.HeightGrid
