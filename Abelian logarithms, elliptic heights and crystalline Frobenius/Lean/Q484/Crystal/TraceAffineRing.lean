import Mathlib

namespace Q484.Crystal
open Polynomial

theorem trace_affine_ring {L U : Type*} [Field L] [Field U] [Algebra L U]
    (V : WeierstrassCurve L) (u v : U)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆)
    (x : U) (hx : x ∈ Algebra.adjoin L ({u,v} : Set U)) :
    ∃ A B : L[X], x = aeval u A + aeval u B * v := by
  let S : Subalgebra L U := {
    carrier := {z | ∃ A B : L[X], z = aeval u A + aeval u B * v}
    algebraMap_mem' := fun a => ⟨C a, 0, by simp⟩
    zero_mem' := ⟨0, 0, by simp⟩
    one_mem' := ⟨1, 0, by simp⟩
    add_mem' := by
      rintro _ _ ⟨A,B,rfl⟩ ⟨D,E,rfl⟩
      refine ⟨A+D, B+E, ?_⟩
      rw [map_add, map_add]
      ring
    mul_mem' := by
      rintro _ _ ⟨A,B,rfl⟩ ⟨D,E,rfl⟩
      refine ⟨A*D + B*E*(X^3 + C V.a₂*X^2 + C V.a₄*X + C V.a₆),
        A*E + B*D - B*E*(C V.a₁*X + C V.a₃), ?_⟩
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      linear_combination (aeval u B * aeval u E) * src
  }
  have h : Algebra.adjoin L ({u,v} : Set U) ≤ S := by
    apply Algebra.adjoin_le
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact ⟨X, 0, by simp⟩
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact ⟨0, 1, by simp⟩
  exact h hx

end Q484.Crystal
