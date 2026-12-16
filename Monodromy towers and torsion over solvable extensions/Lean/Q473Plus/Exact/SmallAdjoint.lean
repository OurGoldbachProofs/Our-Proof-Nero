import Q473Plus.Exact.JointAdjoint
import Q473Plus.Exact.RelativeOpenSpan
namespace Q473Plus.Exact
open NormedSpace Module Filter Topology Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
    [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A] [Group G]

theorem small_adjoint (a : G →* A) (k : ℕ) :
    ∀ᶠ x in 𝓝 (0 : A), x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius →
      (∃ g, exp x = a g) → ∀ M : Submodule ℤ_[p] A,
      (∀ g y, y ∈ M → a g * y * a g⁻¹ ∈ M) → ∀ y ∈ M, x*y-y*x ∈ scaled (p : ℤ_[p]) k M := by
  let b := Module.finBasis ℚ_[p] A
  let T := Set.range fun u : G => fun i => a u * b i * a u⁻¹
  have ct : Continuous (fun x : A => fun i => x*b i-b i*x) := by fun_prop
  have lim := ct.tendsto 0
  simp only [zero_mul,mul_zero,sub_zero] at lim
  filter_upwards [lim.eventually (relative_open_span (p := p) T k)] with x h
  rintro hx ⟨g,he⟩ M stable y hy
  have sub := h (joint_adjoint a b g x hx he)
  let f := fun z : Fin (finrank ℚ_[p] A) → A => ∑ i, b.repr y i • z i
  have mem : f (fun i => x*b i-b i*x) ∈ scaled (p : ℤ_[p]) k M := by
    obtain ⟨z,hz,eq⟩ := sub
    rw [← eq]
    refine ⟨f z,?_,?_⟩
    · clear eq
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨u,rfl⟩ := hz
        have t := stable u y hy
        rw [← b.sum_repr y] at t
        simpa only [f,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc] using! t
      | zero => simp [f]
      | add z w _ _ h1 h2 => simpa [f,smul_add,Finset.sum_add_distrib] using M.add_mem h1 h2
      | smul c z _ ih =>
        unfold f
        simp only [Pi.smul_apply,smul_comm _ c,← Finset.smul_sum]
        exact M.smul_mem c ih
    · change (p : ℤ_[p])^k • f z = f ((p : ℤ_[p])^k • z)
      simp only [f,Finset.smul_sum,Pi.smul_apply,smul_comm ((p : ℤ_[p])^k)]
  rw [← b.sum_repr y]
  simpa only [f,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,smul_sub,
    Finset.sum_sub_distrib] using mem
end Q473Plus.Exact
