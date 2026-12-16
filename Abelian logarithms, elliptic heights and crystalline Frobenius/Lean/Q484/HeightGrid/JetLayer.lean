import Q484.HeightGrid.JetTail

namespace Q484.HeightGrid
open NumberField MvPolynomial
noncomputable section
variable {F V K T : Type} [Field F] [NormedField K]

/-- Every small factor is counted once. The remaining polynomial contains
the untruncated final substitution, including the zeta values. -/
def markedLayer (h : ℕ) (s : Finset T) (jet : T → MvPolynomial V F)
    (small : T → Fin h → MvPolynomial V F) :=
  ∑ t ∈ s, jet t * ∏ j, small t j

theorem markedLayer_gauss (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (h : ℕ) (s : Finset T) (jet : T → MvPolynomial V F)
    (small : T → Fin h → MvPolynomial V F)
    (φ : MvPolynomial V F →+* K) (B r : ℝ) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (radius : T → Fin h → ℝ) (pos : ∀ t j, 0 ≤ radius t j)
    (hj : ∀ t ∈ s, ‖φ (jet t)‖ * ∏ j, radius t j ≤ B)
    (hs : ∀ t ∈ s, ∀ j, ‖φ (small t j)‖ ≤ radius t j * r) :
    ‖φ (markedLayer h s jet small)‖ ≤ B * r ^ h := by
  classical
  unfold markedLayer
  rw [map_sum]
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, norm_zero]; positivity
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht]
    refine (ultra _ _).trans (max_le ?_ (ih (fun u hu => hj u (Finset.mem_insert_of_mem hu))
      (fun u hu => hs u (Finset.mem_insert_of_mem hu))))
    rw [map_mul, map_prod, norm_mul, norm_prod]
    refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun j _ => norm_nonneg (φ (small t j))) (fun j _ => hs t (by simp) j)) (norm_nonneg _)).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hj t (by simp)) (pow_nonneg hr _)

variable [NumberField F]

theorem jetCut_finite (a : ℕ → MvPolynomial V F) (cut : ℕ)
    (v : FinitePlace F) (d : V →₀ ℕ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ n ≤ cut, v ((a n).coeff d) ≤ B) :
    v ((jetCut a cut).coeff d) ≤ B := by
  unfold jetCut
  rw [MvPolynomial.coeff_sum]
  suffices ∀ s : Finset ℕ, s ⊆ Finset.range (cut + 1) →
      v (∑ n ∈ s, (a n).coeff d) ≤ B from this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => intro; simpa using hB
  | @insert n s hn ih =>
    intro sub
    rw [Finset.sum_insert hn]
    exact (map_add_le_max v _ _).trans (max_le
      (h n (Nat.le_of_lt_succ (Finset.mem_range.mp (sub (by simp)))))
      (ih (fun k hk => sub (Finset.mem_insert_of_mem hk))))

theorem jetCut_arch (a : ℕ → MvPolynomial V F) (cut : ℕ)
    (v : InfinitePlace F) (d : V →₀ ℕ) (B : ℝ)
    (h : ∀ n ≤ cut, ‖v.embedding ((a n).coeff d)‖ ≤ B) :
    ‖v.embedding ((jetCut a cut).coeff d)‖ ≤ (↑cut + 1 : ℝ) * B := by
  unfold jetCut
  rw [MvPolynomial.coeff_sum, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun n hn => h n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))).trans ?_)
  simp

end
end Q484.HeightGrid

