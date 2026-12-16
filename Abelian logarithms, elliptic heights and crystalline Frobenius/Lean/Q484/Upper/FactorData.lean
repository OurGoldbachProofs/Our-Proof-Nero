import Q484.Upper.Gaussian

namespace Q484.Upper
open Q484.Spectral Q484.Criterion
open scoped Matrix.Norms.Operator

/-- The factorizations, rounded coefficients and error budgets at one
choice of the trace multiplier. The original weight bound and the real
pairing identity are supplied separately by the orbit argument. -/
structure RoundedFactors {Ω J : Type} [Fintype Ω] [Fintype J]
    (T : Ω → J → ℂ) (c : Ω → ℂ) (t : ℕ)
    (p : (Fin t → J) → Polynomial GaussianInt) (d b : ℕ) (L err : ℝ) where
  κ : Type
  [finite : Fintype κ]
  [dec : DecidableEq κ]
  A : Ω → J → Matrix Unit κ ℂ
  B : Ω → J → Matrix Unit κ ℂ
  s : Ω → J → List (Matrix κ κ ℂ × Matrix κ κ ℂ)
  X : Ω → J → Matrix κ Unit ℂ
  Y : Ω → J → Matrix κ Unit ℂ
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
  hwidth : (Fintype.card κ : ℝ) * r ≤ (2 : ℝ) ^ (-(bits : ℝ))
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

theorem RoundedFactors.bound {Ω J : Type} [Fintype Ω] [Fintype J]
    {T : Ω → J → ℂ} {c : Ω → ℂ} {t : ℕ}
    {p : (Fin t → J) → Polynomial GaussianInt} {d b : ℕ} {L err : ℝ}
    (data : RoundedFactors T c t p d b L err)
    (hc : ∀ i, ‖c i‖ ≤ (2 : ℝ) ^ L)
    (hreal : (∑ i, c i • powerVector (T i) t) =
      traceVector (fun j => ((∑ i, c i • powerVector (T i) t) j).re)) :
    ‖(∑ i, c i • powerVector (T i) t) -
      traceVector (fun j => dyadicTrunc (gaussianSupport d (p j))
        (gaussianRealCoeff d (p j)) b)‖ ≤ err := by
  letI : Fintype data.κ := data.finite
  letI : DecidableEq data.κ := data.dec
  exact (gaussian_rounding_weights data.A data.B data.s data.X data.Y T data.Z c
    t data.bits data.M data.R data.P data.D L data.H data.hm data.hp data.ht hc
    data.hb data.hh data.hT data.hZ data.ha data.r data.hr data.hwidth data.hunit
    data.he data.hs data.hy data.hx data.δ data.hd data.budget data.hδ
    data.c' data.radius data.hc' data.hz p d b data.mass hreal data.heval data.hmass).trans data.loss

end Q484.Upper
