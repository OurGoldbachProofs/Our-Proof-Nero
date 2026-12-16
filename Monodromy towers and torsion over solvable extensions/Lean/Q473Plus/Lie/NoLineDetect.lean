import Q473Plus.Lie.LatticeLift
import Q473Plus.Lie.IntegralLine
import Q473Plus.Lie.FastGrowth
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace

def fastBound (theory : ∀ r, Decomposition r) (mb : SectionTheorem) (d : ℕ) :=
  fastConstant theory d (repBound mb d)

theorem no_line_detect {p d : ℕ} [Fact p.Prime] {T M K H : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    [Field K] [Algebra ℚ_[p] K] [CharZero K] [IsAlgClosed K] [Group H]
    (mb : SectionTheorem) (rank : Module.finrank ℤ_[p] M ≤ d^2)
    (ι : Mat d p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat d p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    {n : ℕ} (hn : 2 ≤ n) (c : ℕ)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (ρ : M →ₗ[ℤ_[p]] Mat d p)
    (rep : ∀ x y, ρ (A x y) = ρ x * ρ y - ρ y * ρ x)
    (v : Fin d → ℤ_[p]) (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (π : (Mat d p)ˣ →* H) (U D : Subgroup (Mat d p)ˣ) (sub : U ≤ D)
    (dev : ∀ u : (Mat d p)ˣ, (∃ z : Mat d p, (u : Mat d p)-1 = (p : ℤ_[p])^2 • z) → u ∈ D)
    (red : ∀ u g : (Mat d p)ˣ, (∃ z : Mat d p, (u : Mat d p)-(g : Mat d p) =
      (p : ℤ_[p])^n • z) → π u = π g)
    (logs : ∀ g ∈ U, ∃ x : M, ∃ X : Mat d p, ρ x = (p : ℤ_[p])^c • X ∧
      (∃ a : Mat d p, X = (p : ℤ_[p])^2 • a) ∧ exp (ι X) = ι (g : Mat d p))
    (j : ℤ_[p] →+* K) (hj : Function.Injective j)
    (E : T →+* Module.End K (Fin d → K))
    (scalar : ∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
      algebraMap K (Module.End K (Fin d → K)) (algebraMap ℚ_[p] K z))
    (compat : ∀ X w, E (ι X) w = X.map j *ᵥ w)
    (forbid : ∀ W : Subgroup (Mat d p)ˣ, W ≤ D → W.map π = U.map π →
      ∀ x : Fin d → K, x ≠ 0 → ¬ ∀ g ∈ W, ∃ z : K, (g : Mat d p).map j *ᵥ x = z • x) :
    ¬ ∀ i, ∀ y ∈ layer A ⊤ (d^2), (p : ℤ_[p])^(repBound mb d*(n+c)) ∣ (ρ y *ᵥ v) i := by
  intro deep
  have pos : 0 < n+c := by omega
  obtain ⟨B,σ,w,close,near,hB,van⟩ := lattice_lift mb rank (Module.finBasis ℤ_[p] M)
    A ρ rep v pos deep
  have hw := primitive_lift_ne_zero j hj pos prim near
  letI : CompactSpace (Mat d p) := isCompact_univ_iff.mp
    (Submodule.isCompact_of_fg (show (⊤ : Submodule ℤ_[p] (Mat d p)).FG from
      Module.Finite.fg_top))
  refine integral_line_false ι cont inj small hn c (Module.finBasis ℤ_[p] M)
    ρ σ close π U D sub dev red logs E scalar ?_ B hB (d^2) _ hw ?_
  · simpa only [compat] using forbid
  · intro y hy
    rw [compat]
    exact map_mulVec_eq_zero j _ _ (van y hy)

end Q473Plus.Lie.Grid.Model
