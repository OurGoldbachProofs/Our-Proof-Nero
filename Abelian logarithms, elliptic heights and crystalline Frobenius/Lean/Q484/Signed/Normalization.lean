import Q484.Signed.Integration

namespace Q484.Signed

/- §8, lines 3492–3519. The pairing normalization is λ and the lattice
index is m. The formula over the coefficient field is mapped to L. -/
theorem signedRegulator_det {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype ι] [DecidableEq ι] (q : ι → L) (H : Sym2 ι → L) (l m c : K) :
    signedRegulator q H (l ^ Fintype.card ι / m ^ 2) c =
      (algebraMap K L l • ((Matrix.of fun i j => H s(i,j)) +
        algebraMap K L c • Matrix.vecMulVec q q)).det / (algebraMap K L m) ^ 2 := by
  rw [signedRegulator, Matrix.det_smul, Q484.Height.pencil_det, map_div₀,
    map_pow, map_pow, div_mul_eq_mul_div]

end Q484.Signed
