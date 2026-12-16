import Mathlib

namespace Q484.Signed
variable {K U ι : Type*} [Field K] [Field U] [Algebra K U]

private theorem sigma_log_prod (δ : Derivation K U U) (s : Finset ι) (f : ι → U)
    (nz : ∏ i ∈ s, f i ≠ 0) :
    δ (∏ i ∈ s, f i) / (∏ i ∈ s, f i) = ∑ i ∈ s, δ (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at nz
    obtain ⟨ni,ns⟩ := mul_ne_zero_iff.mp nz
    rw [Finset.prod_insert hi,Finset.sum_insert hi,← ih ns,Derivation.leibniz,
      smul_eq_mul,smul_eq_mul]
    field_simp
    <;> ring

theorem sigma_product_derivative (δ : Derivation K U U) (s : Finset ι)
    (l : K) (t : ι → K) (x y D : U)
    (hD : D = algebraMap K U l ^ 2 * ∏ i ∈ s, (x - algebraMap K U (t i)))
    (nz : D ≠ 0) (hx : δ x = 2*y) :
    δ (δ D / D) = ∑ i ∈ s,
      (2*δ y*(x - algebraMap K U (t i)) - 4*y^2)/(x - algebraMap K U (t i))^2 := by
  let f := fun i => x - algebraMap K U (t i)
  have nf (i) : δ (f i) = 2*y := by
    rw [show f i = x - algebraMap K U (t i) from rfl,map_sub,hx,
      Derivation.map_algebraMap,sub_zero]
  rw [hD] at nz
  obtain ⟨nl,np⟩ := mul_ne_zero_iff.mp nz
  have c : δ (algebraMap K U l ^ 2) = 0 := by
    rw [← map_pow,Derivation.map_algebraMap]
  have eq : δ D / D = ∑ i ∈ s, δ (f i) / f i := by
    rw [hD,Derivation.leibniz,c,smul_zero,add_zero,smul_eq_mul,
      mul_div_mul_left _ _ nl]
    exact sigma_log_prod δ s f np
  rw [eq,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have ni : f i ≠ 0 := Finset.prod_ne_zero_iff.mp np i hi
  rw [nf]
  have e := congrArg δ (div_mul_cancel₀ (2*y) ni)
  rw [Derivation.leibniz,nf,smul_eq_mul,smul_eq_mul] at e
  have dy : δ (2*y) = 2*δ y := by
    rw [two_mul,map_add,two_mul]
  rw [dy] at e
  change δ (2*y / f i) = (2*δ y*f i - 4*y^2)/(f i)^2
  rw [eq_div_iff (pow_ne_zero 2 ni)]
  field_simp at e
  linear_combination e

end Q484.Signed
