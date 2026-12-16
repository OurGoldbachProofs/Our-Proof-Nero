import Mathlib

namespace Q473Plus.Exact

variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℤ_[p] V]

/-- The Frattini criterion for a uniform group is applied only after taking the
span of the actual logarithms. The finite quotient is written additively. -/
theorem uniformEntry {Q : Type*} [AddCommGroup Q] [Module ℤ_[p] Q]
    (U H : Subgroup G) (inc : H ≤ U) (hc : IsClosed (H : Set G))
    (log : G → V) (f : V →ₗ[ℤ_[p]] Q)
    (frattini : ∀ K : Subgroup G, K ≤ U → IsClosed (K : Set G) →
      (∀ g ∈ U, ∃ h ∈ K, f (log h) = f (log g)) → K = U)
    (add : ∀ g ∈ U, ∀ h ∈ U, f (log (g*h)) = f (log g) + f (log h))
    (torsion : ∀ z : Q, (p : ℤ_[p]) • z = 0)
    (span : ∀ g ∈ U, log g ∈ Submodule.span ℤ_[p] (log '' (H : Set G))) :
    H = U := by
  have zero : f (log 1) = 0 := by
    have e := add 1 U.one_mem 1 U.one_mem
    rw [one_mul] at e
    exact (add_left_cancel ((add_zero _).trans e)).symm
  have pow (g : G) (hg : g ∈ U) (n : ℕ) :
      f (log (g^n)) = (n : ℤ_[p]) • f (log g) := by
    induction n with
    | zero => simp [zero]
    | succ n ih => rw [pow_succ,add _ (U.pow_mem hg n) _ hg,ih,Nat.cast_succ,add_smul,one_smul]
  apply frattini H inc hc
  intro g hg
  suffices ∀ x ∈ Submodule.span ℤ_[p] (log '' (H : Set G)),
      ∃ h ∈ H, f (log h) = f x from this _ (span g hg)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨h,hh,rfl⟩ := hx; exact ⟨h,hh,rfl⟩
  | zero => exact ⟨1,H.one_mem,zero.trans (map_zero f).symm⟩
  | add x y _ _ ix iy =>
    obtain ⟨a,ha,ea⟩ := ix
    obtain ⟨b,hb,eb⟩ := iy
    exact ⟨a*b,H.mul_mem ha hb,by rw [add _ (inc ha) _ (inc hb),ea,eb,map_add]⟩
  | smul c x _ ih =>
    obtain ⟨a,ha,ea⟩ := ih
    let n := (PadicInt.toZMod c).val
    have diff : c - (n : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      rw [RingHom.mem_ker,map_sub,map_natCast]
      exact sub_eq_zero.mpr (ZMod.natCast_zmod_val (PadicInt.toZMod c)).symm
    rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at diff
    obtain ⟨r,hr⟩ := diff
    refine ⟨a^n,H.pow_mem ha n,?_⟩
    rw [pow a (inc ha),ea,map_smul]
    apply Eq.symm
    rw [← sub_eq_zero,← sub_smul,hr,mul_smul,torsion]

end Q473Plus.Exact
