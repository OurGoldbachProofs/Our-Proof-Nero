import Q484.Tensor.IntegralAction
import Q484.Tensor.ResiduePower
import Q484.Tensor.RamifiedPower
import Q484.Tensor.LocalDegree

namespace Q484.Tensor
open NumberField Module IsDedekindDomain

theorem completion_degree_lower (p : ℕ) [Fact p.Prime] {K : Type*}
    [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    [Algebra ℚ_[p] (v.adicCompletion K)] [ContinuousSMul ℚ_[p] (v.adicCompletion K)]
    [FiniteDimensional ℚ_[p] (v.adicCompletion K)] :
    (Ideal.span {(p : ℤ)}).ramificationIdx' v.asIdeal *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v.asIdeal ≤ finrank ℚ_[p] (v.adicCompletion K) := by
  let e := (Ideal.span {(p : ℤ)}).ramificationIdx' v.asIdeal
  let f := (Ideal.span {(p : ℤ)}).inertiaDeg' v.asIdeal
  let Q := 𝓞 K ⧸ v.asIdeal ^ e
  have hp : (p : 𝓞 K) ∈ v.asIdeal ^ e := ramifiedPowerMem p v.asIdeal
  have hz : (p : Q) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (v.asIdeal ^ e))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  letI : Algebra (ZMod p) Q := (ZMod.castHom (by
    rw [CharP.cast_eq_zero_iff Q (ringChar Q)] at hz
    exact hz) Q).toAlgebra
  have hn : Ideal.absNorm v.asIdeal = p ^ f := residue_absNorm v.asIdeal
  have hc : Nat.card Q = p ^ (e * f) := by
    unfold Q
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow, hn,
      ← pow_mul, Nat.mul_comm f e]
  letI : Finite Q := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  letI : FiniteDimensional (ZMod p) Q := Module.Finite.of_finite
  letI := completionIntegralAlgebra p v
  let inc : v.adicCompletionIntegers K →+ v.adicCompletion K :=
    (v.adicCompletionIntegers K).subtype.toAddMonoidHom
  change e * f ≤ _
  rw [← quotient_power_degree v.asIdeal e f hn]
  exact degree_from_integral_quotient inc Subtype.val_injective (completionIntegral_smul p v)
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
    (Ideal.Quotient.mk (v.asIdeal ^ e)).toAddMonoidHom Ideal.Quotient.mk_surjective
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (completion_p_mem_power v e hp a ha))

end Q484.Tensor
