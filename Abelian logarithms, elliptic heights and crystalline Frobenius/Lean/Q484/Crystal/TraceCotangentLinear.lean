import Mathlib

namespace Q484.Crystal
open MvPolynomial
variable {k D : Type*} [Field k] [CommRing D] [Algebra k D]

theorem trace_cotangent_expansion (η : D →ₐ[k] k) (x z : D)
    (hx : η x = 0) (hz : η z = 0) (F : MvPolynomial Bool k) :
    ∃ a b : D, η a = eval (fun _ => 0) (pderiv false F) ∧
      aeval (fun i : Bool => if i then z else x) F =
        algebraMap k D (eval (fun _ => 0) F) + (a*x + b*z) := by
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨0,0,by simp,by simp⟩
  | add f g hf hg =>
    obtain ⟨a,b,ha,ef⟩ := hf
    obtain ⟨c,d,hc,eg⟩ := hg
    refine ⟨a+c,b+d,by simp only [map_add,ha,hc],?_⟩
    rw [map_add,ef,eg,map_add,map_add]
    ring
  | mul_X f i h =>
    obtain ⟨a,b,_,ef⟩ := h
    cases i
    · refine ⟨aeval (fun i : Bool => if i then z else x) f,0,?_,by simp⟩
      rw [ef]
      simp [hx,hz,Derivation.leibniz,smul_eq_mul,pderiv_X]
    · refine ⟨0,aeval (fun i : Bool => if i then z else x) f,?_,by simp⟩
      simp [Derivation.leibniz,smul_eq_mul,pderiv_X]

theorem trace_cotangent_linear (η : D →ₐ[k] k) (x z : D)
    (hx : η x = 0) (hz : η z = 0) (F : MvPolynomial Bool k)
    (h0 : eval (fun _ => 0) F = 0)
    (hd : eval (fun _ => 0) (pderiv false F) ≠ 0)
    (hf : ∃ u : D, η u ≠ 0 ∧ u * aeval (fun i : Bool => if i then z else x) F = 0) :
    ∃ a b : D, η a ≠ 0 ∧ a*x + b*z ∈ (RingHom.ker η)^2 := by
  obtain ⟨a,b,ha,ef⟩ := trace_cotangent_expansion η x z hx hz F
  obtain ⟨u,hu,h⟩ := hf
  rw [ef,h0,map_zero,zero_add,mul_add,← mul_assoc,← mul_assoc] at h
  refine ⟨u*a,u*b,?_,?_⟩
  · rw [map_mul,ha]
    exact mul_ne_zero hu hd
  · rw [h]
    exact Ideal.zero_mem _

end Q484.Crystal
