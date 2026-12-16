import Mathlib

namespace Q484.Local
universe u
variable {K : Type*} [Field K] {R : Type u} [CommRing R] [IsDomain R] [Algebra K R]

/-- A nonzero relation on an algebraically generating finite family forces
strict dimension loss on an integral component. -/
theorem incidence_relation_drop {ι : Type u} [Finite ι] (g : ι → R)
    [Algebra.IsAlgebraic (Algebra.adjoin K (Set.range g)) R]
    (P : MvPolynomial ι K) (hne : P ≠ 0) (he : MvPolynomial.aeval g P = 0) :
    Algebra.trdeg K R < Cardinal.mk ι := by
  by_contra! h
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K g h
  have hi := algebraicIndependent_iff_injective_aeval.mp hb.1
  exact hne (hi (he.trans (map_zero _).symm))

theorem incidence_hypersurface_drop {ι : Type u} [Finite ι] (g : ι → R)
    (gen : Algebra.adjoin K (Set.range g) = ⊤)
    (P : MvPolynomial ι K) (hne : P ≠ 0) (he : MvPolynomial.aeval g P = 0) :
    Algebra.trdeg K R < Cardinal.mk ι := by
  let inst : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range g)) R := by
    rw [gen]
    constructor
    intro x
    change IsAlgebraic (⊤ : Subalgebra K R)
      (algebraMap (⊤ : Subalgebra K R) R ⟨x, Algebra.mem_top⟩)
    exact isIntegral_algebraMap.isAlgebraic
  exact incidence_relation_drop g P hne he

/-- Singular square matrices on an affine integral component whose
coordinate entries generate its algebra. -/
theorem incidence_determinant_drop {ι : Type u} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R)
    (gen : Algebra.adjoin K (Set.range (fun ij : ι × ι => M ij.1 ij.2)) = ⊤)
    (h : M.det = 0) : Algebra.trdeg K R < Cardinal.mk (ι × ι) := by
  refine incidence_hypersurface_drop _ gen _ (Matrix.det_mvPolynomialX_ne_zero ι K) ?_
  rw [AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval, h]

end Q484.Local
