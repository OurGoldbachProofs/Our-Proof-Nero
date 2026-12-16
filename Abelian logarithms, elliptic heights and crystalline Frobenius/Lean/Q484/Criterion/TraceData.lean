import Q484.Criterion.Exclusion

namespace Q484.Criterion

open NumberField Q484.Spectral

variable {E I K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Field K]

/-- Data for a single application of the finite trace comparison.
The local congruences, geometric interpolation, and ATG bounds are
explicit obligations in the construction of this data. -/
structure TraceData (fp : K) (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ)
    (d f : I → ℂ) (Z : I → E) (a : I) (radius : ℝ) where
  F : Type
  J : Type
  A : Type
  [fieldF : Field F]
  [numberF : NumberField F]
  [finiteJ : Fintype J]
  Y : J → ℝ
  rounded : J → ℝ
  X : J → F
  j : J
  hj : Y j = 1
  q : ℕ
  hq : 0 < q
  R : Ideal (RingOfIntegers F) → Subring F
  frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y
  congruent : fp = 0 → ∀ M : Ideal (RingOfIntegers F), M.IsMaximal →
      localMultiple (2 ^ q) (R M : Set F) (X j)
  err : ∑ i, (Y i - (Algebra.trace ℚ F (X i) : ℝ) - rounded i)^2 < 1
  s : Finset A
  cost : A → ℝ
  u : A → ℝ
  len : A → ℝ
  C : ℝ
  H : ℝ
  γ : ℝ
  ε : ℝ
  scale : ℝ
  data : ℝ
  ideal : ℝ
  δ : ℝ
  hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * ε
  hu : ∑ i ∈ s, u i = 1
  hlen : ∑ i ∈ s, len i = 1 + 2 * γ
  hγ : 0 ≤ γ
  hdim : C + H ≤ scale + data + ε
  hgap : 1 ≤ scale - 2 * H
  hideal : (1 + γ) * scale + data - δ ≤ ideal
  hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2
  t : ℝ
  z : ℝ
  B₁ : ℝ
  B₂ : ℝ
  overhead : ℝ
  r : ℝ
  tol : ℝ
  m : ℝ
  Dhalf : ℝ
  ht : 0 ≤ t
  hr : 0 ≤ r
  he : r ≤ tol
  hm : 0 < m
  hD : 0 < Dhalf
  hq' : m * Dhalf ≤ q
  interp : W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖transformedSample d f Z a i - y i‖ ≤ radius) →
      z ≤ t * (∑ i ∈ s, cost i) + overhead
  atg : rounded ≠ 0 →
      (1 - (Real.log (1 + 3*r) / Real.log 2 + m/(m+q))) * (t*ideal) - z ≤
      (Real.log (1 + 3*r) / Real.log 2 + m/(m+q)) * B₁ + B₂
  size : 0 ≤ t * ideal + B₁
  small : ((3 / Real.log 2) * tol + Dhalf⁻¹) * (t * ideal + B₁) ≤ 1
  budget : 1 + B₂ + overhead < t * γ / 2

theorem TraceData.exclude {fp : K} {W : Submodule ℂ E} {Φ : E →L[ℂ] ℂ}
    {d f : I → ℂ} {Z : I → E} {a : I} {radius : ℝ}
    (D : TraceData fp W Φ d f Z a radius) :
    fp = 0 → W ⊓ LinearMap.ker Φ.toLinearMap < W →
      (∀ i, ∃ z ∈ W ⊓ LinearMap.ker Φ.toLinearMap,
        ‖transformedSample d f Z a i - z‖ ≤ radius) → False := by
  letI := D.fieldF
  letI := D.numberF
  letI := D.finiteJ
  exact exclusion fp W Φ d f Z a radius
    D.Y D.rounded D.X D.j D.hj D.q D.hq D.R
    D.frac D.congruent D.err D.s D.cost D.u D.len D.C
    D.H D.γ D.ε D.scale D.data D.ideal D.δ D.hstep
    D.hu D.hlen D.hγ D.hdim D.hgap D.hideal D.hslack D.t
    D.z D.B₁ D.B₂ D.overhead D.r D.tol D.m D.Dhalf
    D.ht D.hr D.he D.hm D.hD D.hq' D.interp D.atg
    D.size D.small D.budget

end Q484.Criterion
