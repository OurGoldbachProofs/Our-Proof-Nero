import Q473Plus.Exact.ConjugateLog

namespace Q473Plus.Exact
open NormedSpace

variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A]
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

theorem orbitAction (ι : V →ₗ[ℚ_[p]] A) (H : Subgroup Aˣ) (X : H → V)
    (small : ∀ g, ι (X g) ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (lift : ∀ g : H, exp (ι (X g)) = g.val.val)
    (sp : Submodule.span ℚ_[p] (Set.range X) = ⊤) :
    ∃ action : H → V → V, ∀ g x, ι (action g x) = g.val.val * ι x * (g.val⁻¹).val := by
  have mem (g : H) (x : V) : g.val.val * ι x * (g.val⁻¹).val ∈ LinearMap.range ι := by
    have hx : x ∈ Submodule.span ℚ_[p] (Set.range X) := by rw [sp]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h,rfl⟩ := hx
      have eq : g.val.val * exp (ι (X h)) = exp (ι (X (g*h*g⁻¹))) * g.val.val := by
        rw [lift,lift,← Units.val_mul,← Units.val_mul]
        exact congrArg (fun t : H => t.val.val) (inv_mul_cancel_right (g*h) g).symm
      rw [log_intertwine (small h) (small _) eq,mul_assoc,Units.mul_inv,mul_one]
      exact ⟨_,rfl⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add,mul_add,add_mul]
      exact (LinearMap.range ι).add_mem ha hb
    | smul c a _ ha =>
      rw [map_smul,mul_smul_comm,smul_mul_assoc]
      exact (LinearMap.range ι).smul_mem c ha
  exact ⟨fun g x => Classical.choose (mem g x),fun g x => Classical.choose_spec (mem g x)⟩

end Q473Plus.Exact
