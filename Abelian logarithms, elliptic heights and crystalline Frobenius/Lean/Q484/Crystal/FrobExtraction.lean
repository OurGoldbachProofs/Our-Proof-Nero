import Q484.Crystal.FrobFactor

namespace Q484.Crystal

theorem frob_extraction (M L : Type*) [Field M] [Field L] [Algebra M L]
    [Module.Finite M L] (p : ℕ) [Fact p.Prime] [CharP L p]
    (hdeg : Module.finrank (frobenius L p).fieldRange L = p)
    (h : ¬ Algebra.IsSeparable M L) :
    ∃! g : M →+* L, (frobenius L p).comp g = algebraMap M L := by
  choose r hr using frob_factor M L p hdeg h
  have he (x : M) : frobenius L p (r x) = algebraMap M L x := hr x
  let g : M →+* L := {
    toFun := r
    map_one' := (frobenius L p).injective (by rw [he, map_one, map_one])
    map_zero' := (frobenius L p).injective (by rw [he, map_zero, map_zero])
    map_add' := fun x y => (frobenius L p).injective (by rw [he, map_add, map_add, he, he])
    map_mul' := fun x y => (frobenius L p).injective (by rw [he, map_mul, map_mul, he, he]) }
  refine ⟨g, RingHom.ext he, ?_⟩
  intro g' hg'
  apply RingHom.ext
  intro x
  apply (frobenius L p).injective
  exact (DFunLike.congr_fun hg' x).trans (he x).symm

theorem frob_extraction_constant (k : Type*) {M L : Type*} [Field k] [Field M] [Field L]
    [Algebra k M] [Algebra k L] [Algebra M L] [IsScalarTower k M L]
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP k p] [PerfectRing k p]
    (g : M →+* L) (hg : (frobenius L p).comp g = algebraMap M L) (x : k) :
    g (algebraMap k M x) = algebraMap k L ((frobeniusEquiv k p).symm x) := by
  apply (frobenius L p).injective
  have he : frobenius L p (g (algebraMap k M x)) =
      algebraMap M L (algebraMap k M x) := DFunLike.congr_fun hg _
  rw [he, ← IsScalarTower.algebraMap_apply, frobenius_def, ← map_pow]
  exact congrArg (algebraMap k L) ((frobeniusEquiv k p).apply_symm_apply x).symm

end Q484.Crystal
