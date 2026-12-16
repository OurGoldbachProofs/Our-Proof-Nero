import Q484.Crystal.SliceGeneric

namespace Q484.Crystal

open Polynomial WeierstrassCurve

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

private theorem slice_j_formula (W : WeierstrassCurve k) [W.IsElliptic] :
    W.c₄ ^ 3 = W.j * W.Δ := by
  rw [WeierstrassCurve.j, ← W.coe_Δ', mul_right_comm, Units.inv_mul, one_mul]

theorem slice_generic_any (W : WeierstrassCurve k) [W.IsElliptic]
    (l : Fin 5) (h : (sliceLine W l).c₄ ^ 3 ≠ C W.j * (sliceLine W l).Δ)
    (g : k[X] →ₐ[k] L) (hg : Function.Injective g) :
    let _ := slice_elliptic W l g hg
    Transcendental k ((sliceLine W l).map g.toRingHom).j := by
  let T := (sliceLine W l).map g.toRingHom
  have he : T.IsElliptic := slice_elliptic W l g hg
  change Transcendental k T.j
  intro ha
  let E := IntermediateField.adjoin k ({T.j} : Set L)
  have hal : Algebra.IsAlgebraic k E :=
    IntermediateField.isAlgebraic_adjoin_simple (show IsAlgebraic k T.j from ha).isIntegral
  let a : E := ⟨T.j, IntermediateField.subset_adjoin k _ (Set.mem_singleton _)⟩
  have hx : Transcendental k (g X) := by
    rw [transcendental_iff_injective, aeval_algHom, aeval_X_left, AlgHom.comp_id]
    exact hg
  have e : g ((sliceLine W l).c₄ ^ 3) = T.j * g (sliceLine W l).Δ := by
    rw [map_pow]
    have eq := slice_j_formula T
    unfold T at eq
    rw [map_c₄, map_Δ] at eq
    exact eq
  have hp : ((sliceLine W l).c₄ ^ 3).map (algebraMap k E) =
      C a * (sliceLine W l).Δ.map (algebraMap k E) := by
    apply transcendental_iff_injective.mp (hx.extendScalars E)
    rw [map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap,
      aeval_algHom, aeval_X_left, AlgHom.comp_id]
    exact e
  have hz := congrArg (aeval (0 : L)) hp
  rw [map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap] at hz
  have eval0 (P : k[X]) : aeval (0 : L) P = algebraMap k L (evalRingHom 0 P) := by
    simp [aeval_def]
    exact coeff_zero_eq_eval_zero _
  rw [eval0, eval0, map_pow, ← map_c₄, ← map_Δ, slice_zero_map,
    slice_j_formula W, map_mul] at hz
  have hj : algebraMap k L W.j = T.j :=
    mul_right_cancel₀ (W.isUnit_Δ.map (algebraMap k L)).ne_zero hz
  apply h
  apply hg
  rw [map_mul, show g (C W.j) = algebraMap k L W.j from g.commutes _, hj]
  exact e

end Q484.Crystal
