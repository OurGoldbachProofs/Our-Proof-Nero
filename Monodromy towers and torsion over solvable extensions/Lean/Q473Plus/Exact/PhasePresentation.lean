import Q473Plus.Exact.PhaseFamily
namespace Q473Plus.Exact
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {A W : Type} [LieRing A] [LieAlgebra ℚ_[p] A]
    [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
    [NormedRing W] [NormedAlgebra ℚ_[p] W] [Module ℤ_[p] W]
    [IsScalarTower ℤ_[p] ℚ_[p] W] [FiniteDimensional ℚ_[p] W]
    (S : Submodule ℚ_[p] W) (E : A ≃ₗ[ℚ_[p]] S)
local notation "Idx" => SimpleIndex ℚ_[p] A

def PhasePresentation (M : ℕ → Submodule ℤ_[p] W) : Prop :=
  ∃ (B J : Type) (_ : Finite B) (_ : Fintype J) (u : ℕ → B) (w : B → J → A)
    (d : ℕ → Idx → ℤ) (q : ℕ), 0 < q ∧
    (∀ᶠ n in atTop, u (n+q) = u n) ∧
    (∀ s, Submodule.span ℚ_[p] (Set.range (w s)) = ⊤) ∧
    (∀ᶠ n in atTop, M n = Submodule.span ℤ_[p] (Set.range fun j =>
      (E (atomScale (fun i => (p : ℚ_[p]) ^ d n i) (w (u n) j))).val)) ∧
    ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
      ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n

theorem phase_presentation (X : ℕ → Set W)
    (small : ∀ U ∈ 𝓝 (0 : W), ∀ᶠ n in atTop, X n ⊆ U)
    (full : ∀ᶠ n in atTop, Submodule.span ℚ_[p] (X n) = S)
    (per : HasPeriodicScale S E (fun n => Submodule.span ℤ_[p] (X n))) :
    PhasePresentation S E (fun n => Submodule.span ℤ_[p] (X n)) := by
  obtain ⟨d,F,fin,eq,q,hq,cycle,rate⟩ := per
  have good := phase_full E S.subtype Subtype.val_injective X small
    (by simpa using full) d F eq
  obtain ⟨B,J,fb,fj,u,w,hc,gen,span⟩ := phase_family F fin good q cycle
  refine ⟨B,J,fb,fj,u,fun s j => E.symm (w s j),d,q,hq,hc,?_,?_,rate⟩
  · intro s
    have h := congrArg (Submodule.map E.symm.toLinearMap) (span s)
    rw [Submodule.map_span,← Set.range_comp,Submodule.map_top,
      LinearMap.range_eq_top.mpr E.symm.surjective] at h
    exact h
  · filter_upwards [eq,gen] with n hn hw
    rw [hn,hw,Submodule.map_span,Submodule.map_span,← Set.range_comp,← Set.range_comp]
    rfl
end Q473Plus.Exact
