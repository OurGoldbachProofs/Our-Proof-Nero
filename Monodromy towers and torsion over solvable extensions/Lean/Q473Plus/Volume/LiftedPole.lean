import Q473Plus.Volume.SourcePole
import Q473Plus.Volume.PulledCoordinates

open AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    {J : Type} (V : J → X.Opens) [∀ j, Nonempty (V j)] [∀ j, Algebra ℂ Γ(X, V j)]
    {K : Type} [Field K] [Algebra ℂ K] [Algebra K X.functionField]
    [IsScalarTower ℂ K X.functionField] [FiniteDimensional K X.functionField]
    {d : ℕ} (B : Module.Basis (Fin d) X.functionField (KaehlerDifferential ℂ X.functionField))
    (W : J → Module.Basis (Fin d) K (KaehlerDifferential ℂ K))
    (m : ℕ) (fixed : J → X.functionFieldˣ) (x : J → Fin d → K)
    (dx : ∀ j i, KaehlerDifferential.D ℂ K (x j i) = W j i) (s : J → Finset (Fin d))

include dx in
theorem pulled_pole_nonzero (j : J) :
    (∏ i ∈ s j, algebraMap K X.functionField (x j i)) ^ m ≠ 0 := by
  apply pow_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ hi
  have he := coordinateDerivation_self (W j) (x j) (dx j) i
  have hx := (algebraMap K X.functionField).injective (hi.trans (map_zero _).symm)
  rw [hx, map_zero] at he
  exact zero_ne_one he

noncomputable def pulledPole (j : J) : X.functionFieldˣ :=
  Units.mk0 _ (pulled_pole_nonzero X W m x dx s j)

theorem source_coefficients_from_frames
    (hV : ∀ j (z : ℂ), X.germToFunctionField (V j) (algebraMap ℂ Γ(X, V j) z) =
      algebraMap ℂ X.functionField z)
    (A : Submodule ℂ X.functionField)
    (membership : A ≤ ⨅ j, LinearMap.range
      (genericSection X V (sourcePoleFrame X B (fun k => pulledDifferentialBasis X.functionField (W k))
        m (pulledPole X W m x dx s) fixed) j (hV j))) :
    ∃ a : ↥A → ∀ j, Γ(X, V j), ∀ t : ↥A, ∀ j,
      t.val * (∏ i ∈ s j, algebraMap K X.functionField (x j i)) ^ m =
        B.det (pulledDifferentialBasis X.functionField (W j)) ^ m *
          ((fixed j : X.functionField) * X.germToFunctionField (V j) (a t j)) := by
  choose a ha using fun t : ↥A => fun j => source_pole_coefficient X V B
    (fun k => pulledDifferentialBasis X.functionField (W k)) m (pulledPole X W m x dx s)
    fixed hV t.val (membership t.property) j
  exact ⟨a, ha⟩

end Q473Plus.Volume.Cartier
