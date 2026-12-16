import Q484.Crystal.FineField
import Q484.Signed.Frobenius
import Q484.Signed.Normalization

namespace Q484.Signed
open MvPolynomial Q484.Crystal

/- From the original homogeneous sampling test on the two frames and
the height formula to the two normalized signed determinants. -/
theorem signed_frame {ι F L : Type*} [Field F] [Field L] [Algebra F L]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [IsAlgClosed L] [Infinite L]
    (q t : ι → L) (g h : Sym2 ι → L) (i j : Sym2 ι → ι)
    (A : Matrix (Fin 2) (Fin 2) F) (U B T : Matrix (Fin 2) (Fin 2) L)
    (b : matrixField F T)
    (formula : ∀ z, h z = g z - t (i z) * q (j z) - (b : L) * q (i z) * q (j z))
    (hU : U.det ≠ 0) (hB : B.det = 1) (hT : T = B⁻¹ * A.map (algebraMap F L) * B)
    (hsep : (A.map (algebraMap F L)).trace ^ 2 ≠ 4 * (A.map (algebraMap F L)).det)
    (test : ∀ (k : ℕ) (p : MvPolynomial (Col ι (Sym2 ι)) F), p.IsHomogeneous (2*k) →
      aeval (rawFrame U B (packMarks q t g)) p = 0 →
      ∀ (n : MarkIndex ι (Sym2 ι) → L) (z : Fin 5 → L),
        aeval (rawFrame U (fiveShears z) n) p = 0)
    {a d u v w z l m : matrixField F T}
    (hu : u ≠ 0) (hw : w ≠ 0) (hd : d ≠ 0)
    (hdet : u * z - v * w ≠ 0) (hl : l ≠ 0) (hm : m ≠ 0) :
    let D := fun c : matrixField F T =>
      ((l : L) • ((Matrix.of fun i j => h s(i,j)) +
        (c : L) • Matrix.vecMulVec q q)).det / (m : L) ^ 2
    AlgebraicIndependent (matrixField F T) (fun i : Bool =>
      if i then D (signedSlope a d w z) else D (signedSlope a d u v)) ∧
    Transcendental (matrixField F T)
      ((u : L) * D (signedSlope a d u v) / ((w : L) * D (signedSlope a d w z))) := by
  have hi := fine_over_frame q t g h i j A U B T b formula hU hB hT hsep test
  have hn := div_ne_zero (pow_ne_zero (Fintype.card ι) hl) (pow_ne_zero 2 hm)
  have hs := signed_regulators_of_marked (A := a) q h hi hu hw hd hdet hn
  simp only [signedRegulator_det] at hs
  exact hs

end Q484.Signed
