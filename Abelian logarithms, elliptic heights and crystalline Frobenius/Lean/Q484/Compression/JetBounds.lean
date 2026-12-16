import Q484.Compression.LinearBounds
import Q484.Compression.LogBounds
import Q484.Compression.MultiDegree
import Q484.Smooth.MultiJet

noncomputable section
namespace Q484.Compression
open Q484.Smooth
variable {d J : ℕ}

def jetPower (a : JetIndex d J) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a.val

theorem jetPower_degree (a : JetIndex d J) : (jetPower a).degree = jetDegree a.val := by
  change (∑ k ∈ (jetPower a).support, jetPower a k) = ∑ k, jetPower a k
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  simpa using hk

def jetBoxIndex (a : JetIndex d J) (k : Fin d) : Fin (J+1) :=
  ⟨a.val k, Nat.lt_succ_of_lt ((Finset.single_le_sum
    (f := a.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans_lt a.property)⟩

def jetLog (d J : ℕ) : Matrix (JetIndex d J) (JetIndex d J) ℂ :=
  (tensorLogSubstitution (Fin d) J).submatrix jetBoxIndex jetBoxIndex

theorem jetLog_bound (a b : JetIndex d J) :
    ‖jetLog d J a b‖ ≤ ((J : ℝ) + 1) ^ J := by
  refine (tensorLogSubstitution_bound (jetBoxIndex a) (jetBoxIndex b)).trans ?_
  exact pow_le_pow_right₀ (by simp) b.property.le

theorem jetLinearLog_bound (A : Matrix (Fin d) (Fin d) ℂ) (R : ℝ)
    (hr : 0 ≤ R) (ha : ∀ i j, ‖A i j‖ ≤ R) (a b : JetIndex d J) :
    ‖(jetLog d J * linearSubstitutionMatrix A (jetPower (d := d) (J := J))) a b‖ ≤
      Fintype.card (JetIndex d J) *
        (((J : ℝ) + 1) ^ J * ((d : ℝ) * R) ^ jetDegree b.val) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : JetIndex d J, ((J : ℝ) + 1) ^ J * ((d : ℝ) * R) ^ jetDegree b.val := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul]
      refine mul_le_mul (jetLog_bound a k) ?_ (norm_nonneg _) (by positivity)
      have h := substitution_coeff_norm_le hr ha (jetPower b) (jetPower k)
      rw [Fintype.card_fin, jetPower_degree] at h
      exact h
    _ = _ := by simp

end Q484.Compression
