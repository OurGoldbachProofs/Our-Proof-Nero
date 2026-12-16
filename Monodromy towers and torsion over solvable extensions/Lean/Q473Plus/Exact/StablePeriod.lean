import Q473Plus.Exact.StableBox
namespace Q473Plus.Exact
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {A V R : Type*} [LieRing A] [LieAlgebra ℚ_[p] A]
    [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [Fintype R] [DecidableEq R]
    (E : A ≃ₗ[ℚ_[p]] V) (b : Basis R ℚ_[p] V)
local notation "Idx" => SimpleIndex ℚ_[p] A

set_option maxHeartbeats 800000 in
theorem stable_period (basis : Basis R ℚ_[p] V) (L : ℕ → Submodule ℤ_[p] V)
    (compact : ∀ n, IsCompact (L n : Set V))
    (shrink : ∀ U ∈ 𝓝 (0 : V), ∀ᶠ n in atTop, (L n : Set V) ⊆ U)
    (span : ∀ n, Submodule.span ℚ_[p] (L n : Set V) = ⊤)
    (Q : Submodule ℤ_[p] V) (full : Submodule.span ℚ_[p] (Q : Set V) = ⊤)
    (stable : ∀ x ∈ Q, ∀ n y, y ∈ L n → E ⁅E.symm x,E.symm y⁆ ∈ L n)
    (cq : IsCompact (Q : Set V))
    (B : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V)
    (br : ∀ x y, B x y = E ⁅E.symm x,E.symm y⁆)
    (cb : Continuous fun z : V × V => B z.1 z.2)
    (step : ∀ᶠ n in atTop, L (n+1) = bracketSpan B (L n)) :
    ∃ (d : ℕ → Idx → ℤ) (F : ℕ → Submodule ℤ_[p] V),
      Finite (Set.range F) ∧
      (∀ n, L n = (F n).map (transportScale E fun i => (p : ℚ_[p]) ^ d n i)) ∧
      ∃ q : ℕ, 0 < q ∧ (∀ᶠ n in atTop, F (n+q) = F n) ∧
        ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
          ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n := by
  obtain ⟨P,op,hc,⟨e⟩,box⟩ := integral_box basis
  obtain ⟨U,sub,fu,sp⟩ := stable_box B cb Q P cq hc full op
  have inside (x : V) (h : ∀ i j, ‖atomCoord E basis i j x‖ ≤ 1) : x ∈ P := by
    have eq : ∑ i : Idx, E (atomProj i (E.symm x)) = x := by
      rw [← map_sum,atom_sum,E.apply_symm_apply]
    rw [← eq]
    exact P.sum_mem fun i _ => box _ (h i)
  obtain ⟨d,F,fin,eq,upper,hit,div⟩ := atom_states E basis L compact shrink span U fu
    (fun x hx => stable x (sub hx)) P op
    (fun x hx y hy => by rw [← br];exact sp x hx y hy) e hc inside
  exact ⟨d,F,fin,eq,atom_period E basis B br L step d F fin eq upper hit div⟩
end Q473Plus.Exact
