import Q484.Rank.FromLevels
import Q484.Rank.ClosedImage
import Q484.Rank.OpenLattice

namespace Q484.Rank
open Module Q484.Geometry TopologicalSpace Q484.Main

/-- Conditional corollary in local coordinates. The logarithm image of the
intersection is open in a linear subspace of the predicted dimension. -/
theorem padic_chart_of_levels (p : ℕ) [Fact p.Prime]
    {D M ι ρ G T : Type} [DivisionRing D] [Algebra ℚ D]
    [AddCommGroup M] [Module ℚ M] [Module D M] [IsScalarTower ℚ D M]
    [FiniteDimensional ℚ M] [Fintype ι] [Fintype ρ]

    [Module D (ρ → ℚ)] [IsScalarTower ℚ D (ρ → ℚ)]
    [AddCommGroup G] [AddCommGroup T] [TopologicalSpace T]
    [IsTopologicalAddGroup T] [CompactSpace T]
    (b : Basis ι D M)
    (T₀ : D → (ρ → ℚ) →ₗ[ℚ] (ρ → ℚ))
    (T₁ : D → (ρ → ℚ_[p]) →ₗ[ℚ_[p]] (ρ → ℚ_[p]))
    (hT : ∀ (d : D) (v : ρ → ℚ), T₀ d v = d • v)
    (hext : ∀ d (v : ρ → ℚ), T₁ d (fun i => algebraMap ℚ ℚ_[p] (v i)) =
      fun i => algebraMap ℚ ℚ_[p] (T₀ d v i))
    (L : M →ₗ[ℚ] (ρ → ℚ_[p])) (hfun : ∀ (d : D) (v : M), L (d • v) = T₁ d (L v))
    {P V : Type*} [DecidableEq ι] [AddCommGroup P] [CharZero D]
    [AddCommGroup V] [Module D V]
    [TopologicalSpace (ι → P)] [NoetherianSpace (ι → P)]
    (tr : ∀ a : ι → P, Continuous (fun x : ι → P => a + x))
    (inv : Continuous (fun x : ι → P => -x)) (x : ι → P)
    (r : P →+ V) (j : M →ₗ[D] V) (hj : Function.Injective j) (hb : ∀ i, r (x i) = j (b i))
    (maps : AddSubgroup ((ι → P) →+ P))
    (hproj : ∀ i, detectorProjection i ∈ maps)
    (hsurj : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : P => n • z))
    (components : ∀ f ∈ maps, ∀ i, ∃ d : D,
      (rowComponent f i ≠ 0 → d ≠ 0) ∧ ∀ z, r (rowComponent f i z) = d • r z)
    (hsplit : let B := componentIn (pointClosure (AddSubgroup.zmultiples x) tr inv) tr inv
              B ≠ ⊤ → ∃ (n : ℕ) (e : (ι → P) →+ (ι → P)), 0 < n ∧
                (∀ i, (detectorProjection i).comp e ∈ maps) ∧
                (∀ y, e y ∈ B) ∧ (∀ y ∈ B, e y = n • y))
    {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → ℚ_[p]) (sel : (ι × ρ) ↪ σ)
    (hz : ∀ i : ι × ρ, z (sel i) = L (b i.1) i.2)
    (m : ℚ) (hm : m ≠ 0) {τ : ℂ} (hτ : τ ≠ 0)
    {W : Matrix σ σ ℂ} {base : σ → ℂ}
    (levels : Dense (AddSubgroup.zmultiples x : Set (ι → P)) →
      HasGridLevels (fun i => (m : ℚ_[p]) * z i) τ W base)
    (rat : G →+ M) (e : G →+ T) (log : T →+ (ρ → ℚ_[p]))
    (hlog : Continuous log) (he : ∀ x, log (e x) = L (rat x))
    (Γ : AddSubgroup G) (U : AddSubgroup T) (hU : IsOpen (U : Set T))
    (hker : ∀ y : G, rat y = 0 → ∃ a : ℤ, a ≠ 0 ∧ a • y = 0) :
    ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]),
      finrank ℚ_[p] S = min (Fintype.card ρ) (finrank ℤ Γ) ∧
      log '' (closure ((Γ.map e : AddSubgroup T) : Set T) ∩ (U : Set T)) ⊆ (S : Set (ρ → ℚ_[p])) ∧
      IsOpen {y : S | (y : ρ → ℚ_[p]) ∈ log '' (closure ((Γ.map e : AddSubgroup T) : Set T) ∩ (U : Set T))} := by
  have hr := waldschmidt_of_levels b T₀ T₁ hT hext L hfun tr inv x r j hj hb maps hproj hsurj
    components hsplit z sel hz m hm hτ levels rat e log hlog he Γ U hU hker
  obtain ⟨H, hc, heq⟩ := closed_chart_subgroup (Γ.map e) U hU log hlog
  rw [← heq] at hr ⊢
  exact ⟨Submodule.span ℚ_[p] (H : Set (ρ → ℚ_[p])), hr, Submodule.subset_span,
    open_in_padic_span p H hc⟩

end Q484.Rank
