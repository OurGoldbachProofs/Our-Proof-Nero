import Mathlib

namespace Q484.Compression

open MvPolynomial

variable {I σ : Type*} (e : I → σ →₀ ℕ)
    (T S : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ)

noncomputable def polyMatrix : Matrix I I ℂ :=
  Matrix.of fun i j => (T (monomial (e j) 1)).coeff (e i)

variable [Fintype I]

theorem polyMatrix_mul_of_zero (he : Function.Injective e)
    (hzero : ∀ j d, d ∈ (S (monomial (e j) 1)).support → d ∉ Set.range e →
      ∀ i, (T (monomial d 1)).coeff (e i) = 0) :
    polyMatrix e T * polyMatrix e S = polyMatrix e (T.comp S) := by
  classical
  ext i j
  let f := S (monomial (e j) 1)
  let g := fun d => (T (monomial d 1)).coeff (e i) * f.coeff d
  let r := Finset.univ.image e
  rw [Matrix.mul_apply]
  change (∑ k, g (e k)) = (T f).coeff (e i)
  calc
    _ = ∑ d ∈ r, g d := (Finset.sum_image he.injOn).symm
    _ = ∑ d ∈ r ∪ f.support, g d := by
      refine Finset.sum_subset Finset.subset_union_left ?_
      intro d hd hnot
      have hd' := (Finset.mem_union.mp hd).resolve_left hnot
      have hr : d ∉ Set.range e := by simpa [r] using hnot
      exact (congrArg (fun a => a * f.coeff d) (hzero j d hd' hr i)).trans (zero_mul _)
    _ = ∑ d ∈ f.support, g d := by
      symm
      refine Finset.sum_subset Finset.subset_union_right ?_
      intro d _ hd
      have hz : f.coeff d = 0 := Finsupp.notMem_support_iff.mp hd
      simp [g, hz]
    _ = _ := by
      conv_rhs => rw [f.as_sum, map_sum, coeff_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hm : monomial d (f.coeff d) = f.coeff d • monomial d (1 : ℂ) := by
        rw [← map_smul, smul_eq_mul, mul_one]
      unfold g
      rw [hm, map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem polyMatrix_mul_of_support (he : Function.Injective e)
    (hsupp : ∀ j d, d ∈ (S (monomial (e j) 1)).support → d ∈ Set.range e) :
    polyMatrix e T * polyMatrix e S = polyMatrix e (T.comp S) :=
  polyMatrix_mul_of_zero e T S he fun j d hd hnot => (hnot (hsupp j d hd)).elim

end Q484.Compression


