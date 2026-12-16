import Q484.Signed.SelmerGamma
import Q484.Signed.KummerCocycles

namespace Q484.Signed

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

theorem signed_conj_cocycle (N : Subgroup G) [N.Normal] (γ : G)
    (b : N → M) (hb : b ∈ signedCocycles N M) :
    (fun n : N => γ • b (signedConj N γ n)) ∈ signedCocycles N M := by
  have cont : Continuous (signedConj N γ) := by
    unfold signedConj
    exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  refine ⟨continuous_const.smul (hb.1.comp cont), ?_⟩
  intro n m
  have hmul : signedConj N γ (n * m) = signedConj N γ n * signedConj N γ m := by
    apply Subtype.ext
    change γ⁻¹ * (n.val * m.val) * γ = (γ⁻¹ * n.val * γ) * (γ⁻¹ * m.val * γ)
    group
  change γ • b (signedConj N γ (n * m)) =
    γ • b (signedConj N γ n) + n • (γ • b (signedConj N γ m))
  rw [hmul, hb.2, smul_add]
  apply congrArg (γ • b (signedConj N γ n) + ·)
  change γ • ((γ⁻¹ * n.val * γ) • b (signedConj N γ m)) =
    n.val • (γ • b (signedConj N γ m))
  rw [← mul_smul, ← mul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

end Q484.Signed
