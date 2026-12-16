import Q484.Local.DiscJet
import Q484.Local.DiscOrder
import Q484.Local.Tail

namespace Q484.Local
open MvPolynomial
noncomputable section

variable {n l : ℕ} {F : Type} [NormedField F]
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F)
    (v : Fin n → F) (P : (Fin l → ℕ) → F) (j : Fin l → ℕ)

def discExpansion (a : Fin n → ℕ) : F :=
  ∑ k ∈ discIndices l ((∑ i, j i) + ∑ i, a i),
    P k * (∏ i, discAtIdentity h x v i ^ k i).coeff (discIndex j a)

theorem discJet_truncate (A J : ℕ) (hj : (∑ i, j i) ≤ J) :
    eval (discParameter v) (discJet h x A J P j) =
      ∑ a ∈ discIndices n A, discExpansion h x v P j a * ∏ u, v u ^ a u := by
  rw [discJet_eval, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hA := (mem_discIndices n A a).mp ha
  rw [discExpansion, Finset.sum_mul]
  simp only [mul_assoc]
  symm
  apply Finset.sum_subset
  · intro k hk
    rw [mem_discIndices] at hk ⊢
    omega
  intro k _ hk
  rw [mem_discIndices] at hk
  rw [discOrder h x v k j a (lt_of_not_ge hk), zero_mul, mul_zero]

theorem discJet_tail (ultra : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (A J : ℕ) (hj : (∑ i, j i) ≤ J) {M r δ : ℝ}
    (hm : 0 ≤ M) (hr : 0 ≤ r) (margin : r < δ)
    (hv : ∀ u, ‖v u‖ ≤ r)
    (gauss : ∀ a, ‖discExpansion h x v P j a‖ * δ ^ (∑ i, a i) ≤ M)
    {value : F} (series : HasSum (fun a => discExpansion h x v P j a * ∏ u, v u ^ a u) value) :
    ‖eval (discParameter v) (discJet h x A J P j) - value‖ ≤ M * (r / δ) ^ (A + 1) := by
  rw [discJet_truncate h x v P j A J hj]
  refine taylorGaussTail ultra (discExpansion h x v P j) (fun a => ∏ u, v u ^ a u)
    (fun a => ∑ i, a i) A (discIndices n A) (fun a => (mem_discIndices n A a).mpr)
    hm hr margin gauss ?_ series
  intro a
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun u _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hv u) _)

end
end Q484.Local
