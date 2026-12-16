import Q473Plus.Exact.LogLimit

namespace Q473Plus.Exact
open NormedSpace Topology Filter
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

theorem matrixPower (U : Subgroup Aˣ) [CompactSpace U]
    (small : ∀ g : U, ∃ x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius,
      exp x = g.val.val) (g : U) :
    Tendsto (fun n : ℕ => g^(p^n)) atTop (𝓝 1) := by
  let f := fun g : U => g.val.val
  have cf : Continuous f := Units.continuous_val.comp continuous_subtype_val
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (Units.ext h)
  have emb := cf.isClosedEmbedding inj
  apply emb.isEmbedding.tendsto_nhds_iff.mpr
  obtain ⟨x,hx,he⟩ := small g
  have hr : 0 < (expSeries ℚ_[p] A).radius :=
    lt_of_le_of_lt bot_le (Metric.mem_eball.mp hx)
  have t : Tendsto (fun n : ℕ => (p : ℚ_[p])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  have u := t.smul_const x
  rw [zero_smul] at u
  have h := (Q473Plus.Cad.exp_strict hr).continuousAt.tendsto.comp u
  rw [exp_zero] at h
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  change exp ((p : ℚ_[p])^n • x) = g.val.val ^ (p^n)
  rw [← Nat.cast_pow,padicExpPower hx,he]

end Q473Plus.Exact
