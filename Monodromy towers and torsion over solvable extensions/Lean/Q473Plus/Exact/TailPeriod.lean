import Q473Plus.Exact.StablePeriod
namespace Q473Plus.Exact
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {A V R : Type*} [LieRing A] [LieAlgebra ℚ_[p] A]
    [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [Fintype R] [DecidableEq R]
    (E : A ≃ₗ[ℚ_[p]] V) (b : Basis R ℚ_[p] V)
local notation "Idx" => SimpleIndex ℚ_[p] A

set_option maxHeartbeats 800000 in
theorem tail_period (L : ℕ → Submodule ℤ_[p] V)
    (compact : ∀ᶠ n in atTop, IsCompact (L n : Set V))
    (shrink : ∀ U ∈ 𝓝 (0 : V), ∀ᶠ n in atTop, (L n : Set V) ⊆ U)
    (span : ∀ᶠ n in atTop, Submodule.span ℚ_[p] (L n : Set V) = ⊤)
    (stable : ∀ᶠ j in atTop, ∀ n ≥ j, ∀ x ∈ L j, ∀ y ∈ L n, E ⁅E.symm x,E.symm y⁆ ∈ L n)
    (B : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V)
    (br : ∀ x y, B x y = E ⁅E.symm x,E.symm y⁆)
    (cb : Continuous fun z : V × V => B z.1 z.2)
    (step : ∀ᶠ n in atTop, L (n+1) = bracketSpan B (L n)) :
    ∃ (d : ℕ → Idx → ℤ) (F : ℕ → Submodule ℤ_[p] V),
      Finite (Set.range F) ∧
      (∀ᶠ n in atTop, L n = (F n).map (transportScale E fun i => (p : ℚ_[p]) ^ d n i)) ∧
      ∃ q : ℕ, 0 < q ∧ (∀ᶠ n in atTop, F (n+q) = F n) ∧
        ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
          ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n := by
  classical
  obtain ⟨m,hm⟩ := eventually_atTop.mp (compact.and span)
  obtain ⟨j,hj,hs⟩ := ((eventually_ge_atTop m).and stable).exists
  let T := fun n => L (max j n)
  have eq : ∀ᶠ n in atTop, T n = L n := by
    filter_upwards [eventually_ge_atTop j] with n hn
    exact congrArg L (max_eq_right hn)
  have sh (U : Set V) (hu : U ∈ 𝓝 0) : ∀ᶠ n in atTop, (T n : Set V) ⊆ U := by
    filter_upwards [eq,shrink U hu] with n h hn
    rwa [h]
  have st : ∀ᶠ n in atTop, T (n+1) = bracketSpan B (T n) := by
    filter_upwards [eventually_ge_atTop j,step] with n hn he
    simpa [T,max_eq_right hn,max_eq_right (show j ≤ n+1 by omega)] using he
  obtain ⟨d,F,fin,rep,per⟩ := stable_period E (Module.finBasis ℚ_[p] V) T
    (fun n => (hm _ (hj.trans (le_max_left j n))).1) sh
    (fun n => (hm _ (hj.trans (le_max_left j n))).2) (L j) (hm j hj).2
    (fun x hx n => hs _ (le_max_left j n) x hx) (hm j hj).1 B br cb st
  exact ⟨d,F,fin,eq.mono (fun n h => h.symm.trans (rep n)),per⟩
end Q473Plus.Exact
