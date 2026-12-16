import Q473Plus.Exact.ConjugateLog

namespace Q473Plus.Exact
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A] [Group G]

theorem logSpanBracket (ρ : G →* A) (X : G → A)
    (small : ∀ g, X g ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (lift : ∀ g, exp (X g) = ρ g) :
    ∀ x ∈ Submodule.span ℚ_[p] (Set.range X),
      ∀ y ∈ Submodule.span ℚ_[p] (Set.range X),
        x*y-y*x ∈ Submodule.span ℚ_[p] (Set.range X) := by
  let S := Submodule.span ℚ_[p] (Set.range X)
  have conj (g h : G) : ρ g * X h * ρ g⁻¹ = X (g*h*g⁻¹) := by
    have eq : ρ g * exp (X h) = exp (X (g*h*g⁻¹)) * ρ g := by
      rw [lift,lift,← map_mul,← map_mul,inv_mul_cancel_right]
    rw [log_intertwine (small h) (small _) eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  have neg (g : G) : exp (-X g) = ρ g⁻¹ := by
    have hn : -X g ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius := by
      simpa only [Metric.mem_eball,edist_dist,dist_zero_right,norm_neg] using small g
    calc
      _ = (ρ g⁻¹ * ρ g) * exp (-X g) := by rw [← map_mul,inv_mul_cancel,map_one,one_mul]
      _ = ρ g⁻¹ := by
        rw [mul_assoc,← lift g,← exp_add_of_commute_of_mem_ball
          (Commute.refl (X g)).neg_right (small g) hn,add_neg_cancel,exp_zero,mul_one]
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    apply log_bracket_mem S (small g) hy
    intro n
    rw [lift,neg,← map_pow,← map_pow,inv_pow]
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h,rfl⟩ := hy
      rw [conj]
      exact Submodule.subset_span ⟨_,rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add,add_mul]; exact S.add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm,smul_mul_assoc]; exact S.smul_mem c ha
  | zero => simp
  | add a b _ _ ha hb =>
    rw [add_mul,mul_add,add_sub_add_comm]
    exact S.add_mem ha hb
  | smul c a _ ha =>
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub]
    exact S.smul_mem c ha

end Q473Plus.Exact
