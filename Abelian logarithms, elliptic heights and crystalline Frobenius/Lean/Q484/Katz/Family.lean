import Q484.Katz.UnitRoot
import Q484.Katz.Short

namespace Q484.Katz
open Q484.Crystal MvPolynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
    [CharZero F] [CharZero K]

theorem upper_ne_zero {M : Matrix (Fin 2) (Fin 2) K} (gen : KatzOrbit F M) :
    M 0 1 ≠ 0 := by
  intro h
  have hh := gen (X (0,1)) (by rw [aeval_X]; exact h)
    !![M.trace, 1; -M.det, 0] (by simp [Matrix.trace, Fin.sum_univ_two])
    (by simp [Matrix.det_fin_two])
  rw [aeval_X] at hh
  exact one_ne_zero (show (1 : K) = 0 from hh)

theorem unit_nonzero {M : Matrix (Fin 2) (Fin 2) K} (gen : KatzOrbit F M)
    {v : Fin 2 → K} {u : K} (hv : v ≠ 0) (hu : M.mulVec v = u • v) :
    unitValue v ≠ 0 := by
  intro h
  have h1 := (katz_normalize gen hv hu).1
  have h0 : v 0 = 0 :=
    (div_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (by norm_num : (12 : K) ≠ 0))).resolve_right h1
  have hz : M 0 1 * v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0] using congrFun hu 0
  exact (mul_ne_zero (upper_ne_zero gen) h1) hz

/-- Data in the short basis, indexed by the two coefficients of
y² = 4x³ - g₂x - g₃. A generator of the slope-zero line need not be
normalized. The matrices A and B are for the CM lift and comparison. -/
structure ShortFamily (F K : Type*) [Field F] [Field K] where
  ordinary : K → K → Prop
  frob : K → K → Matrix (Fin 2) (Fin 2) K
  generator : K → K → Fin 2 → K
  liftFrob : K → K → Matrix (Fin 2) (Fin 2) F
  comparison : K → K → Matrix (Fin 2) (Fin 2) K
  endRing : K → K → Type
  [ringEnd : ∀ x y, Ring (endRing x y)]

attribute [instance] ShortFamily.ringEnd

namespace ShortFamily
variable (D : ShortFamily F K)

def zeroModel (x y : K) : Prop :=
  D.ordinary x y ∧ unitValue (D.generator x y) = 0

def zeroAt (j : K) : Prop := by
  classical
  exact if j = 0 then D.zeroModel 0 1 else if j = 1728 then D.zeroModel 1 0
    else D.zeroModel (shortG₂ j) (shortG₃ j)

def scalarEnd (x y : K) : Prop := Function.Surjective (Int.cast : ℤ → D.endRing x y)

def admissible (x y : K) : Prop :=
  x ^ 3 - 27 * y ^ 2 ≠ 0 ∧ IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y ∧
    D.ordinary x y ∧ D.scalarEnd x y

/-- The upstream double-frame and transport obligations are universal over
the algebraic non-CM ordinary locus, independent of the zero being tested. -/
def transport : Prop :=
  ∀ x y, D.admissible x y →
    (D.comparison x y).det = 1 ∧
    D.frob x y = (D.comparison x y)⁻¹ * (D.liftFrob x y).map (algebraMap F K) *
      D.comparison x y ∧
    ((D.liftFrob x y).map (algebraMap F K)).trace ^ 2 ≠
      4 * ((D.liftFrob x y).map (algebraMap F K)).det

def sampling : Prop :=
  ∀ x y, D.admissible x y →
    ∀ p : MvPolynomial (Empty ⊕ (Fin 2 × Fin 2)) F,
      aeval (markedEntries Empty.elim (D.comparison x y)) p = 0 →
      ∀ (n : Empty → K) (z : Fin 5 → K), aeval (markedEntries n (fiveShears z)) p = 0

theorem orbit [IsAlgClosed K] (tr : D.transport) (sample : D.sampling)
    {x y : K} (h : D.admissible x y) : KatzOrbit F (D.frob x y) := by
  obtain ⟨det,eq,sep⟩ := tr x y h
  exact orbit_of_double_frame (D.liftFrob x y) (Empty.elim : Empty → K)
    (D.comparison x y) (D.frob x y) det eq sep (sample x y h)

theorem zero_transcendental [IsAlgClosed K] (tr : D.transport) (sample : D.sampling)
    (slope : ∀ x y, D.ordinary x y → D.generator x y ≠ 0 ∧
      ∃ u : K, (D.frob x y).mulVec (D.generator x y) = u • D.generator x y)
    (sb83 : ∀ j, D.zeroAt j → j ≠ 0 → j ≠ 1728 →
      D.scalarEnd (shortG₂ j) (shortG₃ j))
    {j : K} (hz : D.zeroAt j) (h0 : j ≠ 0) (h1728 : j ≠ 1728) :
    Transcendental ℚ j := by
  intro hj
  have hz' : D.zeroModel (shortG₂ j) (shortG₃ j) := by
    simpa [zeroAt, h0, h1728] using hz
  obtain ⟨h₂,h₃⟩ := short_algebraic hj
  have ha : D.admissible (shortG₂ j) (shortG₃ j) :=
    ⟨shortDisc_ne_zero h0 h1728,h₂,h₃,hz'.1,sb83 j hz h0 h1728⟩
  obtain ⟨hv,u,hu⟩ := slope _ _ hz'.1
  exact unit_nonzero (D.orbit tr sample ha) hv hu hz'.2

end ShortFamily
end Q484.Katz
