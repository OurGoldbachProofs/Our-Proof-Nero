import Q484.Rank.Conclusion
import Q484.Rank.Generators
import Q484.Main.Level
import Q484.Geometry.Coordinates

namespace Q484.Rank
open Module Q484.Geometry TopologicalSpace Q484.Main

/-- Conditional §11 interface. The upper construction must produce the
levels for the dense tuple. The embedding selects ordinary logarithms
among the coordinates on the universal vector extension. -/
theorem waldschmidt_of_levels
    {D M ι ρ K G T : Type} [DivisionRing D] [Algebra ℚ D]
    [AddCommGroup M] [Module ℚ M] [Module D M] [IsScalarTower ℚ D M]
    [FiniteDimensional ℚ M] [Fintype ι] [Fintype ρ]
    [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [Module D (ρ → ℚ)] [IsScalarTower ℚ D (ρ → ℚ)]
    [AddCommGroup G] [AddCommGroup T] [TopologicalSpace T]
    [IsTopologicalAddGroup T] [CompactSpace T]
    (b : Basis ι D M)
    (T₀ : D → (ρ → ℚ) →ₗ[ℚ] (ρ → ℚ))
    (T₁ : D → (ρ → K) →ₗ[K] (ρ → K))
    (hT : ∀ (d : D) (v : ρ → ℚ), T₀ d v = d • v)
    (hext : ∀ d (v : ρ → ℚ), T₁ d (fun i => algebraMap ℚ K (v i)) =
      fun i => algebraMap ℚ K (T₀ d v i))
    (L : M →ₗ[ℚ] (ρ → K)) (hfun : ∀ (d : D) (v : M), L (d • v) = T₁ d (L v))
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
    {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → K) (sel : (ι × ρ) ↪ σ)
    (hz : ∀ i : ι × ρ, z (sel i) = L (b i.1) i.2)
    (m : ℚ) (hm : m ≠ 0) {τ : ℂ} (hτ : τ ≠ 0)
    {W : Matrix σ σ ℂ} {base : σ → ℂ}
    (levels : Dense (AddSubgroup.zmultiples x : Set (ι → P)) →
      HasGridLevels (fun i => (m : K) * z i) τ W base)
    (rat : G →+ M) (e : G →+ T) (log : T →+ (ρ → K))
    (hlog : Continuous log) (he : ∀ x, log (e x) = L (rat x))
    (Γ : AddSubgroup G) (U : AddSubgroup T) (hU : IsOpen (U : Set T))
    (hker : ∀ y : G, rat y = 0 → ∃ a : ℤ, a ≠ 0 ∧ a • y = 0) :
    finrank K (Submodule.span K
      (log '' (closure ((Γ.map e : AddSubgroup T) : Set T) ∩ (U : Set T)))) =
      min (Fintype.card ρ) (finrank ℤ Γ) := by
  classical
  obtain ⟨n, v, hind, hgen⟩ := exists_rational_generators Γ rat hker
  refine waldschmidt_log_rank b (fun d => rationalMatrix (T₀ d)) ?_ L
    (log_matrix_action T₀ T₁ hext L hfun) tr inv x r j hj hb maps hproj hsurj
    components hsplit ?_ rat e log hlog he Γ U hU v hind hgen
  · intro d w i
    rw [← hT]
    exact rationalMatrix_apply (T₀ d) w i
  · intro hd
    have h := (independent_of_levels ℚ z m hm sel hτ (levels hd)).2.2
    rw [show z ∘ sel = (fun i : ι × ρ => L (b i.1) i.2) from funext hz] at h
    exact h

end Q484.Rank
