import Mathlib

namespace Q484.Curve
open Filter Topology MvPolynomial

variable {F L R X ι : Type*} [Field F] [CommRing R] [Algebra F R]
    [NontriviallyNormedField L] [Algebra F L] [TopologicalSpace X]
    (φ : X → R →ₐ[F] L) (x : X) (cont : ∀ r, ContinuousAt (fun z => φ z r) x)
    (p q : ι → R) (hq : ∀ i, φ x (q i) ≠ 0)

include cont hq in
theorem polynomial_fraction_germ (a : MvPolynomial ι F) :
    ∃ u v : R, φ x v ≠ 0 ∧ ∀ᶠ z in 𝓝 x,
      aeval (fun i => φ z (p i) / φ z (q i)) a = φ z u / φ z v := by
  induction a using MvPolynomial.induction_on with
  | C c => exact ⟨algebraMap F R c,1,by simp,by simp⟩
  | add a b ha hb =>
    obtain ⟨u,v,hv,h1⟩ := ha
    obtain ⟨r,s,hs,h2⟩ := hb
    refine ⟨u*s + v*r,v*s,by rw [map_mul]; exact mul_ne_zero hv hs,?_⟩
    filter_upwards [h1,h2,(cont v).eventually_ne hv,(cont s).eventually_ne hs] with z he hf hv' hs'
    rw [map_add,he,hf,map_add,map_mul,map_mul,map_mul]
    exact div_add_div _ _ hv' hs'
  | mul_X a i ha =>
    obtain ⟨u,v,hv,h1⟩ := ha
    refine ⟨u*p i,v*q i,by rw [map_mul]; exact mul_ne_zero hv (hq i),?_⟩
    filter_upwards [h1] with z he
    rw [map_mul,he,aeval_X,map_mul,map_mul,div_mul_div_comm]

include cont hq in
theorem polynomial_fraction_relation (rel : ∀ r, φ x r = 0 → ∀ᶠ z in 𝓝 x, φ z r = 0)
    (a : MvPolynomial ι F) (ha : aeval (fun i => φ x (p i) / φ x (q i)) a = 0) :
    ∀ᶠ z in 𝓝 x, aeval (fun i => φ z (p i) / φ z (q i)) a = 0 := by
  obtain ⟨u,v,hv,h⟩ := polynomial_fraction_germ φ x cont p q hq a
  have hu : φ x u = 0 := (div_eq_zero_iff.mp (h.self_of_nhds.symm.trans ha)).resolve_right hv
  filter_upwards [h,rel u hu] with z hz hu'
  rw [hz,hu',zero_div]

end Q484.Curve

