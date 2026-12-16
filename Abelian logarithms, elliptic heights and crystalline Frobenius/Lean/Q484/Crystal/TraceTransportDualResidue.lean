import Q484.Crystal.TraceTransportGraphBase

namespace Q484.Crystal
open TrivSqZeroExt

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

def traceDualResidue (A : Type*) [CommRing A] : DualNumber A →+* A :=
  (fstHom A A A).toRingHom

theorem trace_dual_residue_pd {I : Ideal A} (g : DividedPowers I) :
    (splitPD g A).IsDPMorphism g (traceDualResidue A) := splitPD_fst g

@[simp] theorem trace_dual_residue_apply (t : DualNumber A) :
    traceDualResidue A t = t.fst := rfl

@[simp] theorem trace_dual_residue_graph (d : Derivation R A A) :
    (traceDualResidue A).comp (splitGraph d) = RingHom.id A :=
  RingHom.ext fun _ => rfl

@[simp] theorem trace_dual_residue_graph_alg (d : Derivation R A A) :
    (traceDualResidue A).comp (traceGraphAlg d).toRingHom = RingHom.id A :=
  trace_dual_residue_graph d

@[simp] theorem trace_dual_residue_inl (A : Type*) [CommRing A] :
    (traceDualResidue A).comp (algebraMap A (DualNumber A)) = RingHom.id A :=
  RingHom.ext fun _ => rfl

theorem trace_dual_residue_curve (W : WeierstrassCurve A) (s : A →+* DualNumber A)
    (hs : (traceDualResidue A).comp s = RingHom.id A) :
    (W.map s).map (traceDualResidue A) = W := by
  rw [WeierstrassCurve.map_map,hs,WeierstrassCurve.map_id]

@[simp] theorem trace_dual_residue_curve_graph (W : WeierstrassCurve A) (d : Derivation R A A) :
    (W.map (splitGraph d)).map (traceDualResidue A) = W :=
  trace_dual_residue_curve W _ (trace_dual_residue_graph d)

@[simp] theorem trace_dual_residue_curve_graph_alg (W : WeierstrassCurve A) (d : Derivation R A A) :
    (W.map (traceGraphAlg d).toRingHom).map (traceDualResidue A) = W :=
  trace_dual_residue_curve W _ (trace_dual_residue_graph_alg d)

@[simp] theorem trace_dual_residue_curve_inl (W : WeierstrassCurve A) :
    (W.map (algebraMap A (DualNumber A))).map (traceDualResidue A) = W :=
  trace_dual_residue_curve W _ (trace_dual_residue_inl A)

end Q484.Crystal
