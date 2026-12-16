import Q484.Main.Orbit
import Q484.Main.Anchor
import Q484.Main.Recovery
import Q484.Criterion.TraceData

/-! The final finite-level implication in Theorem 1.1.  This is an
intermediate theorem. Producing the levels from an abelian variety
requires the comparison, sampling and stopping constructions. -/

namespace Q484.Main
open Q484.Readout Q484.Criterion MvPolynomial Matrix
noncomputable section

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

/-- A single grid together with a stable subspace and its arithmetic data.
The anchor is fixed before the grid and is included as a separate node. -/
structure GridLevel (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (b : ι → ℂ)
    (f : MvPolynomial ι ℚ) (a : ι → ℤ) (fp : K)
    (Φ : PowerSpace ι k →L[ℂ] ℂ) where
  count : ℕ
  nodes : Fin count → ι → ℂ
  d : Option (Fin count) → ℂ
  W : Submodule ℂ (PowerSpace ι k)
  stable : ∀ u : ι → ℂ, ∀ x ∈ W, tensorShear k u x ∈ W
  v : PowerSpace ι k
  hv : v ∈ W
  radius : ℝ
  anchor : ‖Φ‖ * (‖translate k τ U b (fun i => (a i : ℂ))‖ *
    ‖sample k τ U b - v‖) < ‖Φ (sample k τ U (fun i => (a i : ℂ)))‖ / 2
  precision :
    let z : Option (Fin count) → ι → ℂ := fun j => Option.elim j (fun i => (a i : ℂ)) nodes
    let T := fun i => translate k τ U b (z i)
    let Z := fun i => sample k τ U (z i)
    let h := sample k τ U b
    ∀ i, (1 + ‖Φ‖ / (‖Φ (Z none)‖ / 2) *
        (‖Z none‖ + ‖T none‖ * ‖h - v‖)) *
        (‖d i‖ * (‖T i‖ * ‖h - v‖ +
          ‖aeval (z i) f / aeval (z none) f‖ * (‖T none‖ * ‖h - v‖))) ≤ radius
  traceData :
    let z : Option (Fin count) → ι → ℂ := fun j => Option.elim j (fun i => (a i : ℂ)) nodes
    TraceData fp W Φ d (fun i => aeval (z i) f) (fun i => sample k τ U (z i)) none radius

omit [CharZero K] in
theorem grid_nonzero {k : ℕ} {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ} {b : ι → ℂ}
    {f : MvPolynomial ι ℚ} {a : ι → ℤ} {fp : K}
    {Φ : PowerSpace ι k →L[ℂ] ℂ} {c : ℂ}
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (read : ∀ z, Φ (sample k τ U z) = c * aeval z f)
    (L : GridLevel k τ U b f a fp Φ) : fp ≠ 0 := by
  let z : Option (Fin L.count) → ι → ℂ := fun i => Option.elim i (fun j => (a j : ℂ)) L.nodes
  refine stableCriterion fp L.W Φ (fun i => translate k τ U b (z i))
    (fun i => L.stable _) (sample k τ U b) L.v L.hv L.d
    (fun i => aeval (z i) f) (fun i => sample k τ U (z i))
    (fun i => sample_eq_translate k hτ U b (z i)) none c L.radius ha
    (fun i => read (z i)) L.anchor L.precision ?_
  exact L.traceData.exclude

/-- Remaining construction at one marked logarithm, with explicit
quantifiers over degrees, rational forms, integral anchors and grids. -/
def HasGridLevels (x : ι → K) (τ : ℂ) (U : Matrix ι ι ℂ) (b : ι → ℂ) : Prop :=
  ∀ (f : MvPolynomial ι ℚ), f ≠ 0 → aeval x f = 0 →
    ∀ (r : ℕ), 2 ≤ r → f.totalDegree ≤ r →
    ∀ (a : ι → ℤ), aeval (fun i => (a i : ℂ)) f ≠ 0 →
    ∀ (c : (Fin (Fintype.card ι * r) → Letter ι) → ℚ),
      (∀ z, continuousRationalFunctional ℂ c (sample _ τ U z) = U.det ^ r * aeval z f) →
      Nonempty (GridLevel (Fintype.card ι * r) τ U b f a (aeval x f)
        (continuousRationalFunctional ℂ c))

theorem independent_of_levels {κ : Type} (F : Type) [Field F] [CharZero F]
    [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (x : ι → K) (n : ℚ) (hn : n ≠ 0) (j : κ ↪ ι)
    {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ} {b : ι → ℂ}
    (levels : HasGridLevels (fun i => (n : K) * x i) τ U b) :
    AlgebraicIndependent F x ∧ AlgebraicIndependent F (x ∘ j) ∧
      AlgebraicIndependent ℚ (x ∘ j) := by
  apply recoverCoordinates F x n hn j
  intro f hf hzero
  obtain ⟨a, ha⟩ := integralAnchor (K := ℂ) f hf
  obtain ⟨c, hc⟩ := sample_readout f (max 2 f.totalDegree) (le_max_right ..) τ U
  obtain ⟨L⟩ := levels f hf hzero _ (le_max_left ..) (le_max_right ..) a ha c hc
  exact grid_nonzero hτ ha hc L hzero

end
end Q484.Main
