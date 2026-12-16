import Q484.Smooth.SimplexMass
import Q484.Upper.PolyWordDegree

namespace Q484.ExtensionsFull
open Q484.Smooth MvPolynomial
open scoped Classical

theorem letterMassWord {F X W Ξ : Type} [Field F] [Fintype X] [DecidableEq X]
    (τ : F →+* ℂ) (letters : Ξ → Matrix X X (MvPolynomial W F))
    (L : List Ξ) {d n : ℕ} {H : ℝ} (hH : 0 ≤ H) (hn : L.length ≤ n)
    (h : ∀ q ∈ L, ∀ i j, (letters q i j).totalDegree ≤ d ∧
      ∑ e ∈ (letters q i j).support, ‖τ ((letters q i j).coeff e)‖ ≤ H)
    (i j : X) :
    let p := (L.map letters).prod i j
    p.totalDegree ≤ n*d ∧ ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤
      (1 + (Fintype.card X:ℝ)*H)^n := by
  intro p
  have hm (f : MvPolynomial W F) :
      (∑ e ∈ f.support, ‖τ (f.coeff e)‖) = simplexMass (MvPolynomial.map τ f) := by
    simp only [simplexMass,support_map_of_injective f τ.injective,coeff_map]
  rw [hm]
  suffices p.totalDegree ≤ L.length*d ∧ simplexMass (MvPolynomial.map τ p) ≤
      (1 + (Fintype.card X:ℝ)*H)^L.length from
    ⟨this.1.trans (Nat.mul_le_mul_right d hn),this.2.trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hH)) hn)⟩
  unfold p
  clear p hn
  induction L generalizing i with
  | nil =>
    by_cases hij : i = j
    · simp only [List.map_nil,List.prod_nil,Matrix.one_apply,if_pos hij,totalDegree_one,
        List.length_nil,zero_mul,map_one,pow_zero,true_and]
      simpa using (simplexMass_C (ι := W) 1)
    · simp [Matrix.one_apply,hij,simplexMass]
  | cons q L ih =>
    have head := h q List.mem_cons_self
    have tail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [List.map_cons,List.prod_cons,Matrix.mul_apply,List.length_cons,Nat.succ_mul,
      Nat.add_comm (L.length*d),pow_succ]
    constructor
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (head i a).1 (tail a).1)
    · rw [map_sum]
      refine (simplexMass_sum _ _).trans ?_
      have aux (a : X) := (head i a).2
      simp only [hm] at aux
      refine (Finset.sum_le_sum (g := fun _ : X => H * (1 + (Fintype.card X:ℝ)*H)^L.length) fun a _ => ?_).trans ?_
      · rw [map_mul]
        exact (simplexMass_mul _ _).trans (mul_le_mul (aux a) (tail a).2
          (simplexMass_nonneg _) hH)
      · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        have ht : 0 ≤ (1 + (Fintype.card X:ℝ)*H)^L.length := by positivity
        linarith only [ht]

#print axioms letterMassWord
end Q484.ExtensionsFull

