import Q484.Crystal.PDSplitDerivation
import Q484.Crystal.TraceTransportDual

namespace Q484.Crystal
open TrivSqZeroExt
variable {R S B : Type*} [CommRing R] [CommRing S] [CommRing B]

def traceGraphChain (f : R →+* S) (a : S) : DualNumber R →+* DualNumber S where
  toFun t := ⟨f t.fst,a*f t.snd⟩
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact map_zero f
    · change a*f 0 = 0
      rw [map_zero,mul_zero]
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one f
    · change a*f 0 = 0
      rw [map_zero,mul_zero]
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add f x.fst y.fst
    · change a*f (x.snd+y.snd) = a*f x.snd+a*f y.snd
      rw [map_add,mul_add]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul f x.fst y.fst
    · change a*f (x.fst*y.snd+x.snd*y.fst) =
        f x.fst*(a*f y.snd)+(a*f x.snd)*f y.fst
      rw [map_add,map_mul,map_mul]
      ring

theorem trace_graph_chain_inl (f : R →+* S) (a : S) (x : R) :
    traceGraphChain f a (algebraMap R (DualNumber R) x) =
      algebraMap S (DualNumber S) (f x) := by
  apply TrivSqZeroExt.ext
  · rfl
  · change a*f 0 = 0
    rw [map_zero,mul_zero]

theorem trace_graph_chain_eps (f : R →+* S) (a : S) :
    traceGraphChain f a DualNumber.eps = algebraMap S (DualNumber S) a * DualNumber.eps := by
  change traceGraphChain f a DualNumber.eps = inl a * DualNumber.eps
  apply TrivSqZeroExt.ext
  · change f 0 = a*0
    rw [map_zero,mul_zero]
  · rw [DualNumber.snd_mul,DualNumber.snd_eps,DualNumber.fst_eps,fst_inl,snd_inl,
      mul_one,mul_zero,add_zero]
    change a*f 1 = a
    rw [map_one,mul_one]

theorem trace_graph_chain_comp [Algebra B R] (f : R →+* R)
    (d : Derivation B R R) (a : R) (h : ∀ x, d (f x) = a*f (d x)) :
    (traceGraphChain f a).comp (splitGraph d) = (splitGraph d).comp f :=
  RingHom.ext fun x => TrivSqZeroExt.ext rfl (h x).symm

theorem trace_graph_chain_matrix (f : R →+* S) (a : S) {n : Type*} [DecidableEq n]
    (M : Matrix n n R) (i j : n) :
    traceGraphChain f a (traceTransportDual 1 M i j) =
      traceTransportDual 1 (a • M.map f) i j := by
  apply TrivSqZeroExt.ext
  · change f ((1 : Matrix n n R) i j) = (1 : Matrix n n S) i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  · rfl

theorem trace_transport_graph_chain [Algebra B R] (f : R →+* R)
    (d : Derivation B R R) (a : R) (h : ∀ x, d (f x) = a*f (d x)) :
    ∃ g : DualNumber R →+* DualNumber R,
      (∀ x, g (algebraMap R (DualNumber R) x) = algebraMap R (DualNumber R) (f x)) ∧
      g DualNumber.eps = algebraMap R (DualNumber R) a * DualNumber.eps ∧
      g.comp (splitGraph d) = (splitGraph d).comp f ∧
      ∀ {n : Type*} [DecidableEq n] (M : Matrix n n R) (i j : n),
        g (traceTransportDual 1 M i j) = traceTransportDual 1 (a • M.map f) i j :=
  ⟨traceGraphChain f a,trace_graph_chain_inl f a,trace_graph_chain_eps f a,
    trace_graph_chain_comp f d a h,fun M i j => trace_graph_chain_matrix f a M i j⟩

end Q484.Crystal
