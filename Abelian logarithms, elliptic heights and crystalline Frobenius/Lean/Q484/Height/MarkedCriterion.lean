import Q484.Crystal.Frame
import Q484.Main.Anchor
import Q484.Readout.Continuous
import Q484.Criterion.StableCriterion
import Q484.Criterion.TraceData

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
noncomputable section

variable {I J K : Type} [Field K] [CharZero K]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

abbrev MarkPower (I J : Type) (r : ℕ) := (Fin (2*r) → Col I J) → ℂ

def markedSample (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (z : MarkIndex I J → ℂ) : MarkPower I J r :=
  pureCoordinates (2*r) (rawFrame U 1 z)

/-- Rational tensor coefficients for the normalized columns in §6. -/
theorem marked_coefficients (U : Matrix (Fin 2) (Fin 2) ℂ)
    (p : MvPolynomial (MarkIndex I J) ℚ) :
    ∃ (r : ℕ) (c : (Fin (2*r) → Col I J) → ℚ),
      ∀ z, continuousRationalFunctional ℂ c (markedSample r U z) =
        U.det ^ r * aeval z p := by
  obtain ⟨r, q, hq, he⟩ := homogeneousReading (K := ℂ)
    (denominator ℚ (ι := I) (κ := J))
    (fun i : MarkIndex I J => numerator ℚ (.inl i))
    (denominator_homogeneous ℚ) (fun i => numerator_homogeneous ℚ (.inl i)) p
  obtain ⟨c, hc⟩ := homogeneous_word_expansion q hq
  refine ⟨r, c, fun z => ?_⟩
  have h := he (rawFrame U 1 z) z (fun i => frame_num ℚ U 1 z (by simp) (.inl i))
  rw [frame_den, hc ℂ] at h
  exact h

/-- The remaining finite-level inputs are the stable comparison space,
the simultaneous approximation and the arithmetic data of the grid. -/
structure MarkedGrid (U : Matrix (Fin 2) (Fin 2) ℂ)
    (p : MvPolynomial (MarkIndex I J) ℚ) (fp : K)
    (a : MarkIndex I J → ℤ) (r : ℕ) (Φ : MarkPower I J r →L[ℂ] ℂ) where
  count : ℕ
  z : Option (Fin count) → MarkIndex I J → ℂ
  anchorNode : z none = fun i => (a i : ℂ)
  d : Option (Fin count) → ℂ
  W : Submodule ℂ (MarkPower I J r)
  T : Option (Fin count) → MarkPower I J r →L[ℂ] MarkPower I J r
  stable : ∀ i, ∀ x ∈ W, T i x ∈ W
  h : MarkPower I J r
  orbit : ∀ i, markedSample r U (z i) = T i h
  v : MarkPower I J r
  hv : v ∈ W
  radius : ℝ
  anchor : ‖Φ‖ * (‖T none‖ * ‖h - v‖) < ‖Φ (markedSample r U (z none))‖ / 2
  precision : ∀ i, (1 + ‖Φ‖ / (‖Φ (markedSample r U (z none))‖ / 2) *
    (‖markedSample r U (z none)‖ + ‖T none‖ * ‖h - v‖)) *
    (‖d i‖ * (‖T i‖ * ‖h - v‖ +
      ‖aeval (z i) p / aeval (z none) p‖ * (‖T none‖ * ‖h - v‖))) ≤ radius
  arithmetic : TraceData fp W Φ d (fun i => aeval (z i) p)
    (fun i => markedSample r U (z i)) none radius

def HasMarkedGrids (U : Matrix (Fin 2) (Fin 2) ℂ) (x : MarkIndex I J → K) : Prop :=
  ∀ p : MvPolynomial (MarkIndex I J) ℚ, p ≠ 0 → aeval x p = 0 →
    ∀ a : MarkIndex I J → ℤ, aeval (fun i => (a i : ℂ)) p ≠ 0 →
      ∀ (r : ℕ) (c : (Fin (2*r) → Col I J) → ℚ),
        (∀ z, continuousRationalFunctional ℂ c (markedSample r U z) =
          U.det ^ r * aeval z p) →
        Nonempty (MarkedGrid U p (aeval x p) a r (continuousRationalFunctional ℂ c))

theorem marked_independent_of_grids (F : Type) [Field F] [CharZero F]
    [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (U : Matrix (Fin 2) (Fin 2) ℂ) (x : MarkIndex I J → K)
    (levels : HasMarkedGrids U x) : AlgebraicIndependent F x := by
  suffices h : AlgebraicIndependent ℚ x from h.extendScalars F
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hn
  obtain ⟨a, ha⟩ := Q484.Main.integralAnchor (K := ℂ) p hn
  obtain ⟨r, c, hc⟩ := marked_coefficients U p
  obtain ⟨D⟩ := levels p hn hp a ha r c hc
  exact stableCriterion (aeval x p) D.W (continuousRationalFunctional ℂ c)
    D.T D.stable D.h D.v D.hv D.d (fun i => aeval (D.z i) p)
    (fun i => markedSample r U (D.z i)) D.orbit none (U.det ^ r) D.radius
    (by rw [D.anchorNode]; exact ha) (fun i => hc (D.z i))
    D.anchor D.precision D.arithmetic.exclude hp

end
end Q484.Height
