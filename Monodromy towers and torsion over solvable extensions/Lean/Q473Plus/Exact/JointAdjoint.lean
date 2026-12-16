import Q473Plus.Exact.ConjugateLog
import Q473Plus.Exact.OpenSpan
namespace Q473Plus.Exact
open Filter Topology NormedSpace Module
variable {p : ℕ} [Fact p.Prime] {A G ι : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
    [Group G] [Fintype ι]

theorem joint_adjoint (a : G →* A) (b : ι → A) (g : G) (x : A)
    (hx : x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius) (ex : exp x = a g) :
    (fun i => x*b i-b i*x) ∈ Submodule.span ℚ_[p]
      (Set.range fun u : G => fun i => a u * b i * a u⁻¹) := by
  let S := Submodule.span ℚ_[p] (Set.range fun u : G => fun i => a u * b i * a u⁻¹)
  have hn : -x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius := by
    simpa only [Metric.mem_eball,edist_dist,dist_zero_right,norm_neg] using hx
  have neg : exp (-x) = a g⁻¹ := by
    calc
      _ = (a g⁻¹ * a g) * exp (-x) := by rw [← map_mul,inv_mul_cancel,map_one,one_mul]
      _ = a g⁻¹ := by
        rw [mul_assoc,← ex,← exp_add_of_commute_of_mem_ball
          (Commute.refl x).neg_right hx hn,add_neg_cancel,exp_zero,mul_one]
  have hr : 0 < (expSeries ℚ_[p] A).radius := lt_of_le_of_lt bot_le (Metric.mem_eball.mp hx)
  have ht : Tendsto (fun n : ℕ => exp (-x) ^ (p^n)) atTop (𝓝 (1 : A)) := by
    have h := (Q473Plus.Cad.exp_strict hr).continuousAt.tendsto
    have t : Tendsto (fun n : ℕ => (p : ℚ_[p])^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
    have u := t.smul_const (-x)
    rw [zero_smul] at u
    simpa only [Function.comp_def,exp_zero,← padicExpPower hn,Nat.cast_pow] using h.comp u
  let f := fun n : ℕ => ((p : ℚ_[p])^n)⁻¹ •
    ((fun i => a (g^(p^n)) * b i * a (g^(p^n))⁻¹) - b)
  have lim : Tendsto f atTop (𝓝 (fun i => x*b i-b i*x)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have l := (((padicLogLimit hx).mul_const (b i)).sub ((padicLogLimit hx).const_mul (b i))).mul ht
    rw [mul_one] at l
    apply l.congr'
    refine Eventually.of_forall fun n => ?_
    simp only [smul_mul_assoc,mul_smul_comm,← smul_sub]
    rw [sub_mul _ 1 (b i),mul_sub (b i) _ 1,mul_one,one_mul,sub_sub_sub_cancel_right,
      sub_mul,mul_assoc (b i),ex,neg,← map_pow,← map_pow,inv_pow,← map_mul,mul_inv_cancel,map_one,mul_one]
    rfl
  have hb : b ∈ S := Submodule.subset_span ⟨1,by simp⟩
  exact S.closed_of_finiteDimensional.mem_of_tendsto lim (Eventually.of_forall fun n =>
    S.smul_mem _ (S.sub_mem (Submodule.subset_span ⟨g^(p^n),rfl⟩) hb))
end Q473Plus.Exact
