import Q484.Signed.Comparison
import Q484.Signed.Integration

namespace Q484.Signed
open PowerSeries
open scoped Matrix

/- Lines 3501–3639. The proportionality factor s is common to both
coordinates of the arithmetic vector. Only the constant matrix is used.
The representation of this vector, the cleared reciprocity identities
and ideal multiplicativity for the arithmetic modules remain inputs. -/
theorem orders_of_marked {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (q : ι → L) (H : Sym2 ι → L) (hi : AlgebraicIndependent K (Sum.elim q H))
    {A B u v w z t : K} (hu : u ≠ 0) (hw : w ≠ 0) (hB : B ≠ 0)
    (hdet : u * z - v * w ≠ 0) (ht : t ≠ 0)
    (s : L) (hs : s ≠ 0)
    (V f ξ : Fin 2 → PowerSeries L) (M : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (hM : IsUnit (M.map constantCoeff)) (a : Fin 2 → L)
    (h₀ : a 0 = s * (algebraMap K L u * signedRegulator q H t (signedSlope A B u v)))
    (h₁ : a 1 = s * (algebraMap K L w * signedRegulator q H t (signedSlope A B w z)))
    {r : ℕ} (hr : 0 < r)
    (low : ∀ k < r, signedRowCoeff k (V ᵥ* M) = 0)
    (leading : signedRowCoeff r (V ᵥ* M) = a ᵥ* M.map constantCoeff)
    {h d : PowerSeries L} (hh : h ≠ 0) (hd : d ≠ 0)
    (cross : ∀ i, V i * h = f i * d)
    (hchar : ∀ i, f i ≠ 0 → Associated (f i * d) (ξ i * h))
    (sprung : f 0 ≠ 0 → ∃ c : L, c ≠ 0 ∧ ξ 0 ∣ C c * f 0) :
    (∀ i, (ξ i).order = r ∧ ∃ μ : Lˣ, coeff r (ξ i) = a i * ↑μ) ∧
    (∃ m : ℕ, r ≤ m ∧ (∀ i, (f i).order = m) ∧
      Transcendental K (coeff m (f 0) / coeff m (f 1))) ∧
      AlgebraicIndependent K f := by
  have hratio : Transcendental K (a 0 / a 1) := by
    rw [h₀, h₁, mul_div_mul_left _ _ hs]
    exact (signed_regulators_of_marked (A := A) q H hi hu hw hB hdet ht).2
  have hn : a 0 / a 1 ≠ 0 := by
    intro he
    apply hratio
    rw [he]
    exact isAlgebraic_zero
  have ha (i : Fin 2) : a i ≠ 0 := by
    fin_cases i
    · change a 0 ≠ 0
      exact fun hz => hn (by rw [hz, zero_div])
    · change a 1 ≠ 0
      exact fun hz => hn (by rw [hz, div_zero])
  exact signed_comparison V f ξ M hM a hr ha hratio low leading hh hd cross hchar sprung

end Q484.Signed
