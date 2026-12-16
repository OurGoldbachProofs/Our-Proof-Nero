import Q484.Arch.TraceBasis

namespace Q484.Projection
open Q484.Arch

variable {ι R B K L : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CommRing B] [Algebra R B] [Field K] [Field L] [Algebra K L]
    [Module.Finite K L] [Algebra.IsSeparable K L]
    [Algebra R K] [Algebra B L] [IsFractionRing B L]
    [Algebra R L] [IsScalarTower R B L] [IsScalarTower R K L]

theorem trace_clear (b : Module.Basis ι K L) (basis : ι → B)
    (hb : ∀ i, algebraMap B L (basis i) = b i) (s : B)
    (A : Matrix ι ι R) (v : ι → R)
    (hA : (algebraMap R K).mapMatrix A = Algebra.traceMatrix K b)
    (hv : ∀ i, algebraMap R K (v i) = Algebra.trace K L (b i * algebraMap B L s)) :
    (∑ i, algebraMap R B (∑ j, A.adjugate i j * v j) * basis i) =
      algebraMap R B A.det * s := by
  obtain ⟨hd,hx⟩ := traceBasis_recover_map b (algebraMap B L s) (algebraMap R K) A v hA hv
  have ht (p : R) : algebraMap B L (algebraMap R B p) = algebraMap K L (algebraMap R K p) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  apply IsFractionRing.injective B L
  rw [map_sum, map_mul, ht, ← hx, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, ht, hb, Algebra.smul_def, ← mul_assoc, ← map_mul,
    ← mul_assoc, mul_inv_cancel₀ hd, one_mul]

end Q484.Projection
