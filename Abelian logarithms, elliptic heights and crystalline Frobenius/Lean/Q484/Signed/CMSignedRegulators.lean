import Q484.Signed.CMRegulators
import Q484.Signed.CMSignedBound
import Q484.Signed.Normalization

namespace Q484.Signed
universe u

/-- Joint independence after deleting at most one signed regulator,
with both the pairing scalar and the lattice index included. -/
theorem cm_signed_regulators {I F : Type*} {ι : I → Type*} {K L : Type u}
    [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Nonempty (ι i)]
    (q : ∀ i, ι i → L) (H : ∀ i, Sym2 (ι i) → L)
    (hx : AlgebraicIndependent F (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (q z.1) (H z.1) z.2))
    (hk : Algebra.trdeg F K ≤ 1)
    (l m c d : I → K) (hl : ∀ i, l i ≠ 0) (hm : ∀ i, m i ≠ 0)
    (hcd : ∀ i, c i ≠ d i) :
    ∃ r : Option (I × Bool), AlgebraicIndependent K
      (fun j : {j : I × Bool // some j ≠ r} =>
        let i := j.val.1
        let v := if j.val.2 then d i else c i
        (algebraMap K L (l i) • ((Matrix.of fun a b => H i s(a,b)) +
          algebraMap K L v • Matrix.vecMulVec (q i) (q i))).det / (algebraMap K L (m i)) ^ 2) := by
  have ha := cmRegulators q H hx
  have ht (i : I) : l i ^ Fintype.card (ι i) / m i ^ 2 ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (hl i)) (pow_ne_zero _ (hm i))
  obtain ⟨r,hr⟩ := cm_signed_bound _ ha hk _ c d ht hcd
  refine ⟨r, ?_⟩
  convert hr using 1
  funext j
  exact (signedRegulator_det (q j.val.1) (H j.val.1) (l j.val.1) (m j.val.1)
    (if j.val.2 then d j.val.1 else c j.val.1)).symm

end Q484.Signed
