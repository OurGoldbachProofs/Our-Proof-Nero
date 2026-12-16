import Mathlib
namespace Q484.Crystal
open Polynomial

theorem plane_normal_form {k : Type*} [Field k] (h f : k[X]) (Q : MvPolynomial Bool k) :
    ∃ A B : k[X], ∀ z : Bool → k, z true ^ 2 + h.eval (z false) * z true = f.eval (z false) →
      MvPolynomial.eval z Q = A.eval (z false) + B.eval (z false) * z true := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨C a,0,fun z _ => by simp⟩
  | add P Q hp hq =>
    obtain ⟨A,B,ha⟩ := hp
    obtain ⟨D,E,hd⟩ := hq
    refine ⟨A+D,B+E,fun z hz => ?_⟩
    rw [map_add,ha z hz,hd z hz,eval_add,eval_add]
    ring
  | mul_X P i hp =>
    obtain ⟨A,B,ha⟩ := hp
    cases i
    · refine ⟨A*X,B*X,fun z hz => ?_⟩
      rw [map_mul,ha z hz,MvPolynomial.eval_X,eval_mul,eval_mul,eval_X]
      ring
    · refine ⟨B*f,A-B*h,fun z hz => ?_⟩
      rw [map_mul,ha z hz,MvPolynomial.eval_X,eval_mul,eval_sub,eval_mul,← hz]
      ring

end Q484.Crystal
