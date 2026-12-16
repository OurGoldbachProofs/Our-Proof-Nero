import Q484.Crystal.SliceLine

namespace Q484.Crystal

open Polynomial WeierstrassCurve

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

theorem slice_zero_map (W : WeierstrassCurve k) (l : Fin 5) :
    (sliceLine W l).map (evalRingHom 0) = W := by
  fin_cases l <;> ext <;> simp [WeierstrassCurve.map, sliceLine]

private theorem slice_j_identity (W : WeierstrassCurve k) [W.IsElliptic] :
    W.c₄ ^ 3 = W.j * W.Δ := by
  rw [WeierstrassCurve.j, ← W.coe_Δ', mul_right_comm, Units.inv_mul, one_mul]

theorem slice_elliptic (W : WeierstrassCurve k) [W.IsElliptic] (l : Fin 5)
    (g : k[X] →ₐ[k] L) (hg : Function.Injective g) :
    ((sliceLine W l).map g.toRingHom).IsElliptic := by
  constructor
  rw [map_Δ, isUnit_iff_ne_zero]
  intro h
  have hz := hg (h.trans (map_zero g).symm)
  apply W.isUnit_Δ.ne_zero
  have e := map_Δ (sliceLine W l) (evalRingHom 0)
  rw [slice_zero_map, hz, map_zero] at e
  exact e

theorem slice_generic [IsAlgClosed k] (W : WeierstrassCurve k) [W.IsElliptic]
    (l : Fin 5) (h : (sliceLine W l).c₄ ^ 3 ≠ C W.j * (sliceLine W l).Δ)
    (g : k[X] →ₐ[k] L) (hg : Function.Injective g) :
    let _ := slice_elliptic W l g hg
    Transcendental k ((sliceLine W l).map g.toRingHom).j := by
  let T := (sliceLine W l).map g.toRingHom
  have he : T.IsElliptic := slice_elliptic W l g hg
  change Transcendental k T.j
  intro ha
  have hal : Algebra.IsAlgebraic k (IntermediateField.adjoin k {T.j}) :=
    IntermediateField.isAlgebraic_adjoin_simple (show IsAlgebraic k T.j from ha).isIntegral
  have hm : T.j ∈ IntermediateField.adjoin k {T.j} :=
    IntermediateField.subset_adjoin k _ (Set.mem_singleton _)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin k {T.j})] at hm
  obtain ⟨a, ha'⟩ := IntermediateField.mem_bot.mp hm
  have hl : (sliceLine W l).c₄ ^ 3 = C a * (sliceLine W l).Δ := by
    apply hg
    rw [map_pow, map_mul, show g (C a) = algebraMap k L a from g.commutes a, ha']
    have e := slice_j_identity T
    unfold T at e
    rw [map_c₄, map_Δ] at e
    exact e
  have e := congrArg (evalRingHom (0 : k)) hl
  rw [map_pow, map_mul, ← map_c₄, ← map_Δ, slice_zero_map,
    show evalRingHom (0 : k) (C a) = a from eval_C, slice_j_identity W] at e
  have eq := mul_right_cancel₀ W.isUnit_Δ.ne_zero e
  exact h (by rw [eq]; exact hl)

end Q484.Crystal
