import Q473Plus.Exact.ConjugateLog

namespace Q473Plus.Exact
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Module ℤ_[p] A]
    [IsScalarTower ℤ_[p] ℚ_[p] A] {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]

theorem orbitStable (ι : V →ₗ[ℤ_[p]] A) (inj : Function.Injective ι)
    (H : Subgroup Aˣ) (X : Aˣ → A)
    (small : ∀ g ∈ H, X g ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (lift : ∀ g ∈ H, exp (X g) = g.val)
    (L : Submodule ℤ_[p] V) (span : Submodule.span ℤ_[p] (X '' (H : Set Aˣ)) = L.map ι)
    (g : Aˣ) (normal : ∀ h ∈ H, g*h*g⁻¹ ∈ H)
    (act : V → V) (ad : ∀ x, ι (act x) = g.val * ι x * (g⁻¹).val)
    (x : V) (hx : x ∈ L) : act x ∈ L := by
  let T := Submodule.span ℤ_[p] (X '' (H : Set Aˣ))
  have stable (y : A) (hy : y ∈ T) : g.val * y * (g⁻¹).val ∈ T := by
    unfold T at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h,hh,rfl⟩ := hy
      have eq : g.val * exp (X h) = exp (X (g*h*g⁻¹)) * g.val := by
        rw [lift h hh,lift _ (normal h hh),← Units.val_mul,← Units.val_mul,
          inv_mul_cancel_right]
      rw [log_intertwine (small h hh) (small _ (normal h hh)) eq,mul_assoc,
        Units.mul_inv,mul_one]
      exact Submodule.subset_span ⟨_,normal h hh,rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add,add_mul]; exact T.add_mem ha hb
    | smul c a _ ha =>
      rw [← IsScalarTower.algebraMap_smul ℚ_[p] c a,mul_smul_comm,smul_mul_assoc,
        IsScalarTower.algebraMap_smul]
      exact T.smul_mem c ha
  have h : ι (act x) ∈ L.map ι := by
    rw [ad,← span]
    apply stable
    unfold T
    rw [span]
    exact ⟨x,hx,rfl⟩
  obtain ⟨z,hz,he⟩ := h
  exact inj he ▸ hz

end Q473Plus.Exact
