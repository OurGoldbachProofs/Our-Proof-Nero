import Q473Plus.ExpFilteredGroup
import Q473Plus.Exact.WeightOperatorBlocks
import Q473Plus.Surface.BlockSymplectic
namespace Q473Plus
open Exact.Words Surface Matrix NormedSpace
variable {p n r : ℕ} [Fact p.Prime]

theorem symplectic_word_group
    (external : uniformMatrixExponential p n (weightOperator p n)) (hn : 3 ≤ n) (odd : Odd n)
    (cop : Nat.Coprime r n) (hr : 30*n ≤ r) :
    ∃ (U : Subgroup (blockGSp ℤ_[p] n)) (f : Matrix (Fin n) (Fin n) ℤ_[p] → blockGSp ℤ_[p] n),
      IsOpen (U : Set (blockGSp ℤ_[p] n)) ∧
      (∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h), ∃ M N,
        weightOperator p n M = exp (weightOperator p n Z) ∧
        weightOperator p n N = exp (weightOperator p n (-Z.transpose)) ∧
        (f Z).val.val = Matrix.fromBlocks M 0 0 N) ∧
      (∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        f Z ∈ closure (U.subtype '' (Subgroup.derivedSeries U h : Set U))) ∧
      (∀ h, ∀ x ∈ Subgroup.derivedSeries U h, ∃ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        ∀ v, ∃ u, x.val.val.val.mulVec v - (f Z).val.val.mulVec v = p^(r*2^h/n+2) • u) := by
  obtain ⟨U,f,op,blocks,lower,upper⟩ := exp_filtered_group (weightOperator p n)
    (weightOperator_continuous p n) (weightOperator_injective p n) (weightOperator_small p n)
    external hn odd cop hr (blockSimilitude ℤ_[p] n) (blockSimilitude_continuous ℤ_[p] n)
    (blockGSp ℤ_[p] n).subtype continuous_subtype_val (fun _ => rfl)
  refine ⟨U,f,op,blocks,lower,?_⟩
  intro h x hx
  obtain ⟨Z,hZ,hxz⟩ := upper h x hx
  refine ⟨Z,hZ,fun v => ?_⟩
  obtain ⟨u,hu⟩ := weightedError_eight (by omega : 0 < n) signed_bound
    (Nat.div_mul_le_self (r*2^h) n) hxz v
  rw [Matrix.sub_mulVec,← Nat.cast_pow,Nat.cast_smul_eq_nsmul] at hu
  exact ⟨u,hu⟩
end Q473Plus
