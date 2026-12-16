import Mathlib
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
    [TopologicalSpace V] [ContinuousSMul ℤ_[p] V]

theorem closed_smul_mem (H : AddSubgroup V) (hc : IsClosed (H : Set V))
    (z : ℤ_[p]) {x : V} (hx : x ∈ H) : z • x ∈ H := by
  have c : Continuous (fun a : ℤ_[p] => a • x) := continuous_id.smul continuous_const
  change z ∈ (fun a : ℤ_[p] => a • x) ⁻¹' (H : Set V)
  refine closure_minimal ?_ (hc.preimage c) (PadicInt.denseRange_natCast z)
  rintro _ ⟨n,rfl⟩
  change (n : ℤ_[p]) • x ∈ H
  rw [Nat.cast_smul_eq_nsmul]
  exact H.nsmul_mem hx n

theorem approximate_span [Module.Finite ℤ_[p] V]
    (H : AddSubgroup V) (hc : IsClosed (H : Set V)) (S : Set V)
    (approx : ∀ x ∈ S, ∃ y ∈ H, ∃ z ∈ AddSubgroup.closure S, x - y = p • z) :
    AddSubgroup.closure S ≤ H := by
  let N : Submodule ℤ_[p] V := { H with smul_mem' := fun a _ hx => closed_smul_mem H hc a hx }
  let M := Submodule.span ℤ_[p] S
  have le : AddSubgroup.closure S ≤ M.toAddSubgroup :=
    by rw [AddSubgroup.closure_le]; exact fun _ hx => Submodule.subset_span hx
  have hp : (p : ℤ_[p]) ∈ Ring.jacobson ℤ_[p] := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal,PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (Set.mem_singleton _)
  have sub : M ≤ N := by
    apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian M)
      (le_refl (Ring.jacobson ℤ_[p]))
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨y,hy,z,hz,e⟩ := approx x hx
    have h := Submodule.smul_mem_smul hp (show z ∈ M from le hz)
    rw [Nat.cast_smul_eq_nsmul,← e] at h
    exact Submodule.mem_sup.mpr ⟨y,hy,_,h,by abel⟩
  exact fun _ hx => sub (le hx)
end Q473Plus.Exact
