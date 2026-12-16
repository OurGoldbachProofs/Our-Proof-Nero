import Q473Plus.Exact.RestrictSmall
namespace Q473Plus.Exact
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {A V W : Type*} [LieRing A] [LieAlgebra ℚ_[p] A]
    [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℚ_[p] V]
    [NormedSpace ℚ_[p] W] [Module ℤ_[p] V] [Module ℤ_[p] W]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] W]
    [FiniteDimensional ℚ_[p] V] [ContinuousSMul ℤ_[p] V] [IsUltrametricDist W]
local notation "Idx" => SimpleIndex ℚ_[p] A

theorem restricted_period (E : A ≃ₗ[ℚ_[p]] V) (f : V →ₗ[ℚ_[p]] W) (emb : IsEmbedding f)
    (B : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (C : W →ₗ[ℤ_[p]] W →ₗ[ℤ_[p]] W)
    (br : ∀ x y, B x y = E ⁅E.symm x,E.symm y⁆)
    (cb : Continuous fun z : V × V => B z.1 z.2)
    (eq : ∀ x y, C (f x) (f y) = f (B x y))
    (X : ℕ → Set W) (small : ∀ U ∈ 𝓝 (0 : W), ∀ᶠ n in atTop, X n ⊆ U)
    (span : ∀ᶠ n in atTop, Submodule.span ℚ_[p] (X n) = LinearMap.range f)
    (stable : ∀ᶠ j in atTop, ∀ n ≥ j, ∀ x ∈ Submodule.span ℤ_[p] (X j),
      ∀ y ∈ Submodule.span ℤ_[p] (X n), C x y ∈ Submodule.span ℤ_[p] (X n))
    (step : ∀ᶠ n in atTop, Submodule.span ℤ_[p] (X (n+1)) =
      bracketSpan C (Submodule.span ℤ_[p] (X n))) :
    ∃ (d : ℕ → Idx → ℤ) (F : ℕ → Submodule ℤ_[p] V),
      Finite (Set.range F) ∧
      (∀ᶠ n in atTop, Submodule.span ℤ_[p] (X n) =
        ((F n).map (depthScale E (d n))).map (f.restrictScalars ℤ_[p])) ∧
      ∃ q : ℕ, 0 < q ∧ (∀ᶠ n in atTop, F (n+q) = F n) ∧
        ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
          ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n := by
  let L := fun n => (Submodule.span ℤ_[p] (X n)).comap (f.restrictScalars ℤ_[p])
  obtain ⟨sh,cp⟩ := restrict_small f emb X small
  have h := span.mono fun n hn => restrict_span f emb.injective (X n) hn
  have st : ∀ᶠ j in atTop, ∀ n ≥ j, ∀ x ∈ L j, ∀ y ∈ L n, E ⁅E.symm x,E.symm y⁆ ∈ L n := by
    filter_upwards [stable] with j hj
    intro n hn x hx y hy
    rw [← br]
    change f (B x y) ∈ Submodule.span ℤ_[p] (X n)
    rw [← eq]
    exact hj n hn _ hx _ hy
  have recu : ∀ᶠ n in atTop, L (n+1) = bracketSpan B (L n) := by
    filter_upwards [step,h] with n hn hs
    unfold L
    rw [hn]
    exact restrict_bracket B C (f.restrictScalars ℤ_[p]) emb.injective eq _ hs.1
  obtain ⟨d,F,fin,rep,per⟩ := tail_period E L cp sh (h.mono fun _ a => a.2) st B br cb recu
  refine ⟨d,F,fin,?_,per⟩
  filter_upwards [rep,h] with n hn hs
  unfold depthScale
  rw [← hn]
  exact (Submodule.map_comap_eq_of_le hs.1).symm
end Q473Plus.Exact
