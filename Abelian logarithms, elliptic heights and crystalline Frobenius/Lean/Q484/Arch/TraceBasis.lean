import Mathlib

namespace Q484.Arch
open Matrix

variable {ι K L : Type*} [Fintype ι]
  [Field K] [Field L] [Algebra K L]
  (b : Module.Basis ι K L) (x : L)

/-- The trace column of a rational section in the chart trivialization. -/
theorem traceBasis_column :
    Algebra.traceMatrix K b *ᵥ (fun i => b.repr x i) =
      fun i => Algebra.trace K L (b i * x) := by
  funext i
  change (∑ j, Algebra.traceMatrix K b i j * b.repr x j) =
    Algebra.trace K L (b i * x)
  calc
    _ = Algebra.trace K L (b i * ∑ j, b.repr x j • b j) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
        mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
    _ = _ := by rw [b.sum_repr]

variable [DecidableEq ι] [Module.Finite K L] [Algebra.IsSeparable K L]

theorem traceBasis_det_ne_zero : (Algebra.traceMatrix K b).det ≠ 0 := by
  simpa only [Algebra.discr_def] using Algebra.discr_not_zero_of_basis K b

theorem traceBasis_coordinates :
    (Algebra.traceMatrix K b).det⁻¹ •
      ((Algebra.traceMatrix K b).adjugate *ᵥ
        (fun i => Algebra.trace K L (b i * x))) = fun i => b.repr x i := by
  rw [← traceBasis_column b x, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, inv_smul_smul₀ (traceBasis_det_ne_zero b)]

theorem traceBasis_recover :
    (∑ i, ((Algebra.traceMatrix K b).det⁻¹ *
      (∑ j, (Algebra.traceMatrix K b).adjugate i j * Algebra.trace K L (b j * x))) •
        b i) = x := by
  refine Eq.trans ?_ (b.sum_repr x)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun c : K => c • b i) (congrFun (traceBasis_coordinates b x) i)

/-- A polynomial representative for each trace suffices to recover the
section using a single fixed inverse determinant (paper, line 864). -/
theorem traceBasis_recover_map {R : Type*} [CommRing R]
    (f : R →+* K) (A : Matrix ι ι R) (v : ι → R)
    (hA : f.mapMatrix A = Algebra.traceMatrix K b)
    (hv : ∀ i, f (v i) = Algebra.trace K L (b i * x)) :
    f A.det ≠ 0 ∧
      (∑ i, ((f A.det)⁻¹ * f (∑ j, A.adjugate i j * v j)) • b i) = x := by
  have hd : f A.det = (Algebra.traceMatrix K b).det := by
    rw [RingHom.map_det, hA]
  have ha (i j : ι) : f (A.adjugate i j) = (Algebra.traceMatrix K b).adjugate i j := by
    change f.mapMatrix A.adjugate i j = _
    rw [RingHom.map_adjugate, hA]
  rw [hd]
  refine ⟨traceBasis_det_ne_zero b, ?_⟩
  simp only [map_sum, map_mul, ha, hv]
  exact traceBasis_recover b x

/-- On a normal affine chart, integral basis elements and an integral
trivialized section yield regular representatives of both trace arrays. -/
theorem traceBasis_regular (R : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Algebra R K] [IsFractionRing R K]
    [Algebra R L] [IsScalarTower R K L]
    (hb : ∀ i, IsIntegral R (b i)) (hx : IsIntegral R x) :
    ∃ (A : Matrix ι ι R) (v : ι → R),
      (algebraMap R K).mapMatrix A = Algebra.traceMatrix K b ∧
      (∀ i, algebraMap R K (v i) = Algebra.trace K L (b i * x)) ∧
      A.det ≠ 0 ∧
      (∑ i, ((algebraMap R K A.det)⁻¹ *
        algebraMap R K (∑ j, A.adjugate i j * v j)) • b i) = x := by
  have regular (y : L) (hy : IsIntegral R y) :
      ∃ z : R, algebraMap R K z = Algebra.trace K L y :=
    IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace hy)
  choose a ha using fun i j => regular (b i * b j) ((hb i).mul (hb j))
  choose v hv using fun i => regular (b i * x) ((hb i).mul hx)
  have hA : (algebraMap R K).mapMatrix (Matrix.of a) = Algebra.traceMatrix K b := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    exact ha i j
  obtain ⟨hd, hs⟩ := traceBasis_recover_map b x (algebraMap R K) (Matrix.of a) v hA hv
  refine ⟨Matrix.of a, v, hA, hv, ?_, hs⟩
  intro h
  exact hd (by rw [h, map_zero])

end Q484.Arch
