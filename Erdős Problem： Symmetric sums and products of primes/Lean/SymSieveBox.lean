import SymSieveBoxPair
open Finset Filter
open scoped BigOperators
namespace SymPrime.Sieve
noncomputable section
open scoped Classical
theorem box_sum (r : ℕ) (C : ℝ) (hc : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      ∀ a b : Fin r → ℕ, (∀ i, b i ≤ X) →
      ∑ u ∈ (Fintype.piFinset (fun i => Ico (a i) (b i))).filter
        (fun u => StrictMono (Fin.cons 0 u : Fin (r+1) → ℕ)), boxWeight C u ≤
        D * ∏ i, (((b i - a i : ℕ):ℝ)+ε*X) := by
  have hC : 0 ≤ (1+C)^((r+1)*(r+1))-1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  obtain ⟨K,hk,h⟩ := collision_interval _ hC
  refine ⟨(r+1:ℝ)*(r+1)*(K+1), by positivity, ?_⟩
  intro ε he
  filter_upwards [h ε he] with X hx
  intro a b hb
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun u _ _ => Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg
      (fun _ _ => le_trans zero_le_one (weight_ge hc _)))))
  refine le_trans (sum_le_sum fun u _ => weight_bound hc u) ?_
  rw [sum_comm]
  have bound := sum_le_sum (s := (univ : Finset (Fin (r+1)))) (fun i _ =>
    sum_le_sum (s := (univ : Finset (Fin (r+1)))) (fun j _ =>
      box_pair hC hk.le (by positivity) hx a b hb i j))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at bound
  conv_lhs => arg 2; ext; rw [sum_comm]
  exact le_trans bound (le_of_eq (by ring))
#print axioms box_sum
