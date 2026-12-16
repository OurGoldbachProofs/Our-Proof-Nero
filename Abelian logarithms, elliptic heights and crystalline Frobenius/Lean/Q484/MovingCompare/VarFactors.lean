import Q484.Upper.Gaussian

namespace Q484.MovingCompare
open Q484.Upper
open Q484.Spectral Q484.Criterion
open scoped Matrix.Norms.Operator

/-- The factorizations, rounded coefficients and error budgets at one
choice of the trace multiplier. The original weight bound and the real
pairing identity are supplied separately by the orbit argument. -/
structure VarFactors {Ω J : Type} [Fintype Ω] [Fintype J]
    (T : Ω → J → ℂ) (c : Ω → ℂ) (t : ℕ)
    (p : (Fin t → J) → Polynomial GaussianInt) (d b : ℕ) (L err : ℝ) where
  κ : Ω → Type
  [finite : ∀ i, Fintype (κ i)]
  [dec : ∀ i, DecidableEq (κ i)]
  A : ∀ i, J → Matrix Unit (κ i) ℂ
  B : ∀ i, J → Matrix Unit (κ i) ℂ
  s : ∀ i, J → List (Matrix (κ i) (κ i) ℂ × Matrix (κ i) (κ i) ℂ)
  X : ∀ i, J → Matrix (κ i) Unit ℂ
  Y : ∀ i, J → Matrix (κ i) Unit ℂ
  Z : Ω → J → ℂ
  bits : ℕ
  M : ℝ
  R : ℝ
  P : ℝ
  D : ℝ
  H : ℝ
  hm : 0 ≤ M
  hp : 0 ≤ P
  ht : ∀ i, arrayNorm (T i) + 1 ≤ R
  hb : (Fintype.card Ω : ℝ) ≤ (2 : ℝ) ^ D
  hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ H
  hT : ∀ i j, T i j = (A i j * (((s i j).map Prod.fst).prod * X i j)) () ()
  hZ : ∀ i j, Z i j = (B i j * (((s i j).map Prod.snd).prod * Y i j)) () ()
  ha : ∀ i j, ‖A i j‖ ≤ M
  r : ℝ
  hr : 0 ≤ r
  hwidth : ∀ i, (Fintype.card (κ i) : ℝ) * r ≤ (2 : ℝ) ^ (-(bits : ℝ))
  hunit : r ≤ (2 : ℝ) ^ (-(bits : ℝ))
  he : ∀ i j a b, ‖A i j a b - B i j a b‖ ≤ r
  hs : ∀ i j, ∀ q ∈ s i j, ‖q.1‖ ≤ M ∧ ‖q.2‖ ≤ M ∧ ∀ a b, ‖q.1 a b - q.2 a b‖ ≤ r
  hy : ∀ i j, ‖Y i j‖ ≤ M
  hx : ∀ i j a b, ‖X i j a b - Y i j a b‖ ≤ r
  δ : ℝ
  hd : 0 ≤ δ
  budget : ∀ i j, ((s i j).length + 2 : ℝ) * M ^ ((s i j).length + 1) *
    (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ
  hδ : Real.sqrt (Fintype.card J) * δ ≤ (2 : ℝ) ^ (-P)
  c' : Ω → ℂ
  radius : ℝ
  hc' : ∀ i, ‖c i - c' i‖ ≤ radius
  hz : ∀ i, arrayNorm (Z i) ≤ R
  mass : ℝ
  heval : ∀ j, ((∑ i, c' i • powerVector (Z i) t) j).re =
    ∑ k ∈ gaussianSupport d (p j), (gaussianRealCoeff d (p j) k : ℝ) * (2 : ℝ) ^ k
  hmass : ∀ j, gaussianMass (p j) ≤ mass
  loss : (2 : ℝ) ^ (-P + D + L + H) + (Fintype.card Ω : ℝ) * radius * R ^ t +
    Real.sqrt ((Fintype.card (Fin t → J) : ℝ) * mass ^ 2 / (2 ^ (b+1)) ^ 2) ≤ err

end Q484.MovingCompare
