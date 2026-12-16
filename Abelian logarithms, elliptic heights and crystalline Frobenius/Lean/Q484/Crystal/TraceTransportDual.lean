import Mathlib

namespace Q484.Crystal
open TrivSqZeroExt
variable {A n : Type*} [CommRing A]

def traceTransportDual (F G : Matrix n n A) : Matrix n n (DualNumber A) :=
  Matrix.of fun i j => ⟨F i j,G i j⟩

@[simp] theorem trace_transport_dual_fst (F G : Matrix n n A) (i j : n) :
    (traceTransportDual F G i j).fst = F i j := rfl

@[simp] theorem trace_transport_dual_snd (F G : Matrix n n A) (i j : n) :
    (traceTransportDual F G i j).snd = G i j := rfl

theorem trace_transport_dual_eps (F G : Matrix n n A) :
    traceTransportDual F G = F.map (algebraMap A (DualNumber A)) +
      (DualNumber.eps : DualNumber A) • G.map (algebraMap A (DualNumber A)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Matrix.map_apply]
  apply TrivSqZeroExt.ext
  · rw [trace_transport_dual_fst,fst_add,fst_mul,DualNumber.fst_eps,zero_mul,add_zero]
    rfl
  · rw [trace_transport_dual_snd,snd_add,DualNumber.snd_mul,DualNumber.fst_eps,
      DualNumber.snd_eps,zero_mul,one_mul,zero_add]
    change G i j = 0 + G i j
    rw [zero_add]

variable [Fintype n]

theorem trace_transport_dual_mul_fst (X Y : Matrix n n (DualNumber A)) :
    (X*Y).map TrivSqZeroExt.fst = X.map TrivSqZeroExt.fst * Y.map TrivSqZeroExt.fst := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Matrix.mul_apply,fst_sum,fst_mul]

theorem trace_transport_dual_mul_snd (X Y : Matrix n n (DualNumber A)) :
    (X*Y).map TrivSqZeroExt.snd =
      X.map TrivSqZeroExt.fst * Y.map TrivSqZeroExt.snd +
      X.map TrivSqZeroExt.snd * Y.map TrivSqZeroExt.fst := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,snd_sum,DualNumber.snd_mul,
    Finset.sum_add_distrib]

theorem trace_transport_dual_mul (F G H J : Matrix n n A) :
    traceTransportDual F G * traceTransportDual H J = traceTransportDual (F*H) (F*J+G*H) := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · exact congrArg (fun X : Matrix n n A => X i j) (trace_transport_dual_mul_fst
      (traceTransportDual F G) (traceTransportDual H J))
  · exact congrArg (fun X : Matrix n n A => X i j) (trace_transport_dual_mul_snd
      (traceTransportDual F G) (traceTransportDual H J))

variable [DecidableEq n]

theorem trace_transport_dual_iff (F dF M N : Matrix n n A) :
    traceTransportDual F dF * traceTransportDual 1 M =
      traceTransportDual 1 N * traceTransportDual F 0 ↔ dF = N * F - F * M := by
  rw [trace_transport_dual_mul,trace_transport_dual_mul,mul_one,mul_one,
    one_mul,one_mul,zero_add,add_comm (F*M),eq_sub_iff_add_eq]
  constructor
  · intro h
    exact congrArg (fun X : Matrix n n (DualNumber A) => X.map TrivSqZeroExt.snd) h
  · intro h
    rw [h]

theorem trace_transport_dual_map_iff (F M N : Matrix n n A)
    (v : A → DualNumber A) (hv : ∀ a, (v a).fst = a) :
    F.map v * traceTransportDual 1 M =
      traceTransportDual 1 N * F.map (algebraMap A (DualNumber A)) ↔
    F.map (fun a => (v a).snd) = N * F - F * M := by
  have h : F.map v = traceTransportDual F (F.map (fun a => (v a).snd)) := by
    apply Matrix.ext
    intro i j
    exact TrivSqZeroExt.ext (hv (F i j)) rfl
  have c : F.map (algebraMap A (DualNumber A)) = traceTransportDual F 0 := by
    apply Matrix.ext
    intro i j
    exact TrivSqZeroExt.ext rfl rfl
  rw [h,c,trace_transport_dual_iff]

end Q484.Crystal
