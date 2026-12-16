import Q484.Spectral.LatticeInternal
import Q484.Spectral.LatticeContraction

namespace Q484.Spectral
open scoped Classical
attribute [local instance] FixedPorts.positive

theorem sum_portGate_equiv {Z X E : Type*} [Fintype Z] [Fintype X] [Fintype E]
    (u : Z × X ≃ E) (f : Z → X → ℂ) (x : X) :
    (∑ z, f z x) = ∑ e, portGate ((u.symm e).2 = x) * f (u.symm e).1 (u.symm e).2 := by
  rw [← u.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [portGate]

variable {r R n : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)

noncomputable instance latticeAllWordsFinite :
    Fintype ((e : LatticeEdge P) → ZMod (P e.1).m) := by
  let digits : ∀ e : LatticeEdge P, Fintype (ZMod (P e.1).m) :=
    fun e => inferInstanceAs (Fintype (ZMod (P e.1).m))
  exact @Pi.instFintype (LatticeEdge P) (fun e => ZMod (P e.1).m)
    (Classical.typeDecidableEq _) inferInstance digits

theorem sweepAllEdges
    (V : ∀ i : Fin n, Matrix ((e : nodeOutputs (latticeStart c seq) i) → ZMod (P e.val.1).m)
      ((e : nodeInputs (latticeStop c seq) i) → ZMod (P e.val.1).m) ℂ)
    (w : ∀ i : Fin n, nodeDraw (latticeStop c seq) (fun e => ZMod (P e.1).m) i)
    (x : latticeFrontierWords c seq n) (y : latticeFrontierWords c seq 0) :
    sweepContract (sweepFactors (latticeStart c seq) (latticeStop c seq)
      (fun e => ZMod (P e.1).m) V n le_rfl) w x y =
    ∑ e : (a : LatticeEdge P) → ZMod (P a.1).m,
      portGate (((latticeInternalEquiv c seq ord).symm e).2 = x) *
        ∏ j, sweepFactors (latticeStart c seq) (latticeStop c seq)
          (fun a => ZMod (P a.1).m) V n le_rfl w
          ((latticeInternalEquiv c seq ord).symm e).2 y
          ((latticeInternalEquiv c seq ord).symm e).1 j := by
  exact sum_portGate_equiv (latticeInternalEquiv c seq ord)
    (fun z x' => ∏ j, sweepFactors (latticeStart c seq) (latticeStop c seq)
      (fun e => ZMod (P e.1).m) V n le_rfl w x' y z j) x

end Q484.Spectral
