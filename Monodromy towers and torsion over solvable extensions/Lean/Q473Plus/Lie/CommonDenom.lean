import Mathlib
namespace Q473Plus.Lie.Greenberg
open Polynomial
open scoped nonZeroDivisors

theorem simultaneous (A : Type*) {K ι : Type*}
    [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Fintype ι] (w : ι → K[X]) :
    ∃ q : A, q ≠ 0 ∧ ∃ v : ι → A[X],
      ∀ i, (v i).map (algebraMap A K) = C (algebraMap A K q) * w i := by
  classical
  choose d hd h using fun i => IsLocalization.integerNormalization_spec A⁰ (w i)
  let q := ∏ i, d i
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (hd i)
  have dvd (i : ι) : d i ∣ q := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  choose u hu using dvd
  refine ⟨q,hq,fun i => C (u i) * IsLocalization.integerNormalization A⁰ (w i),?_⟩
  intro i
  rw [Polynomial.map_mul,map_C,h i,hu i,map_mul,map_mul]
  rw [← IsScalarTower.algebraMap_smul K (d i) (w i),smul_eq_C_mul]
  ring

theorem remainder_zero {A K E : Type*} [CommRing A] [Field K] [Field E]
    [Algebra K E] (f : A →+* K) (inj : Function.Injective f)
    (z : E) (M : A[X]) (hm : M.Monic) (hz : M.map f = minpoly K z)
    (g : A[X]) (hg : aeval z (g.map f) = 0) : M ∣ g := by
  rw [← modByMonic_eq_zero_iff_dvd hm]
  apply Polynomial.map_injective f inj
  rw [map_modByMonic f hm,Polynomial.map_zero,modByMonic_eq_zero_iff_dvd (hm.map f),hz]
  exact minpoly.dvd K z hg

end Q473Plus.Lie.Greenberg
