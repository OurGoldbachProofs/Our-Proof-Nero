import Q484.Signed.Regularity
import Q484.Signed.Comparison

namespace Q484.Signed

open PowerSeries
open scoped Matrix

variable {L : Type*} [Field L]

/-- Lines 3555–3570. The three inputs are AC II Definition 2.2.2
in the two root coordinates, Sprung 6.2 and 6.4 with AC II 4.1.1
for the same integral multiple of the rational Kato class, and
Sprung 6.12 for each root. The common scalar is the same in both
columns. No coefficient identity in arbitrary degree is assumed. -/
theorem signed_root_reciprocity
    {Y z roots f : Fin 2 → PowerSeries L}
    {A : Matrix (Fin 2) (Fin 2) (PowerSeries L)}
    {h g : PowerSeries L} {d : L}
    (arith : ∀ j, Y j * h = z j * g)
    (recip : ∀ j, z j = C d * roots j)
    (decomp : ∀ j, roots j = f 0 * A 0 j + f 1 * A 1 j) :
    ∀ j, Y j * h = (f ᵥ* A) j * (C d * g) := by
  intro j
  rw [arith j, recip j, decomp j]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- Lines 3545–3555. Replacing the class by b times the class and
the generator by b*h times a unit changes both fractions by that
same inverse unit. Here W denotes the resulting regular pair. -/
theorem signed_common_rescaling {V W col : Fin 2 → PowerSeries L}
    {b h g h' : PowerSeries L} {u : (PowerSeries L)ˣ}
    (hb : b ≠ 0) (hh : h ≠ 0) (hu : h' = b * h * u.val)
    (old : ∀ i, V i * h = col i * g)
    (new : ∀ i, W i * h' = (b * col i) * g) :
    ∀ i, W i * u.val = V i := by
  intro i
  apply mul_right_cancel₀ (mul_ne_zero hb hh)
  calc
    W i * u.val * (b * h) = W i * h' := by rw [hu]; ring
    _ = (b * col i) * g := new i
    _ = b * (V i * h) := by rw [old i, mul_assoc]
    _ = V i * (b * h) := by ring

/-- Lines 3550–3639. Y is regular by the arithmetic order bound
of AC II 2.4.1(i). Its lowest coefficients below come from part (ii)
under finite p-primary Sha and nonzero strict regulator. The
characteristic comparison and Sprung 7.16 are invoked only after
nonvanishing. The two signed fractions are constructed internally. -/
theorem signed_reciprocity_comparison {K : Type*} [Field K] [Algebra K L]
    (Y z roots f col ξ : Fin 2 → PowerSeries L)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (hA : (A.map constantCoeff).det ≠ 0)
    {h g : PowerSeries L} {d : L} (hh : h ≠ 0) (hg : g ≠ 0) (hd : d ≠ 0)
    (arith : ∀ j, Y j * h = z j * g)
    (recip : ∀ j, z j = C d * roots j)
    (decomp : ∀ j, roots j = f 0 * A 0 j + f 1 * A 1 j)
    (coleman : ∀ i, col i = C d * f i)
    (a : Fin 2 → L) {r : ℕ} (hr : 0 < r) (ha : ∀ i, a i ≠ 0)
    (ht : Transcendental K (a 0 / a 1))
    (low : ∀ k < r, signedRowCoeff k Y = 0)
    (leading : signedRowCoeff r Y = a ᵥ* A.map constantCoeff)
    (hchar : ∀ i, f i ≠ 0 → Associated (col i * g) (ξ i * h))
    (sprung : f 0 ≠ 0 → ∃ c : L, c ≠ 0 ∧ ξ 0 ∣ C c * f 0) :
    (∀ i, (ξ i).order = r ∧ ∃ u : Lˣ, coeff r (ξ i) = a i * ↑u) ∧
    (∃ m : ℕ, r ≤ m ∧ (∀ i, (f i).order = m) ∧
      Transcendental K (coeff m (f 0) / coeff m (f 1))) ∧
      AlgebraicIndependent K f := by
  obtain ⟨v, hv, cross⟩ := signed_regular_decomposition hh hA
    (signed_root_reciprocity arith recip decomp)
  have hu : IsUnit (A.map constantCoeff) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA)
  have hc : (C d : PowerSeries L) ≠ 0 := by
    intro e
    exact hd (by simpa using congrArg (constantCoeff (R := L)) e)
  rw [hv] at low leading
  refine signed_comparison v f ξ A hu a hr ha ht low leading hh (mul_ne_zero hc hg)
    cross ?_ sprung
  intro i hi
  have e : f i * (C d * g) = col i * g := by rw [coleman i]; ring
  rw [e]
  exact hchar i hi

end Q484.Signed
