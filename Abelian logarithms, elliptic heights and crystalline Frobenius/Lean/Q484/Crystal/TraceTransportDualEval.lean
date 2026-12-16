import Q484.Crystal.PDSplit

namespace Q484.Crystal
open TrivSqZeroExt
noncomputable section
section
variable {R S : Type*} [CommRing R] [CommRing S]

def traceDualMap (g : R →+* S) : DualNumber R →+* DualNumber S where
  toFun t := ⟨g t.fst, g t.snd⟩
  map_zero' := by
    apply TrivSqZeroExt.ext <;> exact map_zero g
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one g
    · exact map_zero g
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add g x.fst y.fst
    · exact map_add g x.snd y.snd
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul g x.fst y.fst
    · change g (x.fst*y.snd + x.snd*y.fst) = g x.fst*g y.snd + g x.snd*g y.fst
      rw [map_add,map_mul,map_mul]

@[simp] theorem trace_dual_map_eps (g : R →+* S) :
    traceDualMap g DualNumber.eps = DualNumber.eps := by
  apply TrivSqZeroExt.ext
  · exact map_zero g
  · exact map_one g

@[simp] theorem trace_dual_map_inl (g : R →+* S) (r : R) :
    traceDualMap g (algebraMap R (DualNumber R) r) = algebraMap S (DualNumber S) (g r) := by
  apply TrivSqZeroExt.ext
  · rfl
  · exact map_zero g

theorem trace_dual_map_pd {I : Ideal R} {J : Ideal S}
    {d : DividedPowers I} {d' : DividedPowers J} {g : R →+* S}
    (h : d.IsDPMorphism d' g) :
    (splitPD d R).IsDPMorphism (splitPD d' S) (traceDualMap g) := by
  refine ⟨Ideal.map_le_iff_le_comap.mpr ?_,?_⟩
  · intro t ht
    exact h.ideal_comp (Ideal.mem_map_of_mem g (show t.fst ∈ I from ht))
  · intro n t ht
    change t.fst ∈ I at ht
    apply TrivSqZeroExt.ext
    · exact h.dpow_comp (n := n) t.fst ht
    · cases n with
      | zero => exact (map_zero g).symm
      | succ n =>
        change d'.dpow n (g t.fst) * g t.snd = g (d.dpow n t.fst * t.snd)
        rw [map_mul,h.map_dpow ht]
end

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra (DualNumber R) S]

def traceTransportDualEval : DualNumber S →+* S :=
  (DualNumber.lift (R := S) (A := S) (B := S)
    ⟨(AlgHom.id S S,algebraMap (DualNumber R) S DualNumber.eps),
      by change algebraMap (DualNumber R) S DualNumber.eps *
          algebraMap (DualNumber R) S DualNumber.eps = 0
         rw [← map_mul,DualNumber.eps_mul_eps,map_zero],
      fun _ => Commute.all _ _⟩).toRingHom

theorem trace_dual_eval_apply (t : DualNumber S) :
    traceTransportDualEval R S t = t.fst + algebraMap (DualNumber R) S DualNumber.eps * t.snd := by
  change t.fst + t.snd * algebraMap (DualNumber R) S DualNumber.eps = _
  rw [mul_comm]

@[simp] theorem trace_dual_eval_eps :
    traceTransportDualEval R S DualNumber.eps = algebraMap (DualNumber R) S DualNumber.eps := by
  rw [trace_dual_eval_apply,DualNumber.fst_eps,DualNumber.snd_eps,zero_add,mul_one]

@[simp] theorem trace_dual_eval_inl (s : S) :
    traceTransportDualEval R S (algebraMap S (DualNumber S) s) = s := by
  rw [trace_dual_eval_apply]
  change s + _ * (0 : S) = s
  rw [mul_zero,add_zero]

theorem trace_dual_eval_surjective : Function.Surjective (traceTransportDualEval R S) :=
  fun s => ⟨algebraMap S (DualNumber S) s,trace_dual_eval_inl R S s⟩

theorem trace_dual_eval_comp_inl :
    (traceTransportDualEval R S).comp
      (traceDualMap ((algebraMap (DualNumber R) S).comp (algebraMap R (DualNumber R)))) =
        algebraMap (DualNumber R) S := by
  apply DualNumber.ringHom_ext
  · apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply,trace_dual_map_inl,trace_dual_eval_inl]
  · rw [RingHom.comp_apply,trace_dual_map_eps,trace_dual_eval_eps]

theorem trace_dual_eval_comp [Algebra R S] [IsScalarTower R (DualNumber R) S] :
    (traceTransportDualEval R S).comp (traceDualMap (algebraMap R S)) =
      algebraMap (DualNumber R) S := by
  rw [IsScalarTower.algebraMap_eq R (DualNumber R) S]
  exact trace_dual_eval_comp_inl R S

end
end Q484.Crystal
