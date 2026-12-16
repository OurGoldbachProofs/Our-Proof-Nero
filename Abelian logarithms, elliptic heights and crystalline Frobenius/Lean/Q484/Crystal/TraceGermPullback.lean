import Q484.Crystal.TraceAtlas
import Q484.Crystal.TraceFunctionGerm

namespace Q484.Crystal
open Filter WeierstrassCurve

theorem trace_kernel_cofinite {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    (φ : P →+ Q) [Finite φ.ker] : Tendsto φ cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro b
  by_cases h : ∃ a, φ a = b
  · obtain ⟨a,rfl⟩ := h
    let j : (φ ⁻¹' {φ a}) → φ.ker := fun x => ⟨x.val - a, by
      change φ (x.val - a) = 0
      exact (map_sub φ _ _).trans (sub_eq_zero.mpr x.property)⟩
    apply Finite.of_injective j
    intro x y hxy
    exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val hxy))
  · have he : φ ⁻¹' {b} = ∅ := Set.eq_empty_of_forall_notMem (fun a ha => h ⟨a,ha⟩)
    rw [he]
    infer_instance

private theorem trace_germ_ext {L D S : Type*} [Field L] [Field D] [Algebra L D]
    [CommRing S] (f g : D →+* S) (x y : D)
    [IsFractionRing (Algebra.adjoin L ({x,y} : Set D)) D]
    (hc : ∀ a, f (algebraMap L D a) = g (algebraMap L D a))
    (hx : f x = g x) (hy : f y = g y) : f = g := by
  let R := Algebra.adjoin L ({x,y} : Set D)
  let E : Subalgebra L D := {
    carrier := {z | f z = g z}
    algebraMap_mem' := hc
    one_mem' := by change f 1 = g 1; simp
    zero_mem' := by change f 0 = g 0; simp
    add_mem' := by
      intro a b ha hb
      exact (map_add f a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add g a b).symm)
    mul_mem' := by
      intro a b ha hb
      exact (map_mul f a b).trans ((congrArg₂ (· * ·) ha hb).trans (map_mul g a b).symm)
  }
  have he : R ≤ E := by
    apply Algebra.adjoin_le
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact hx
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact hy
  apply IsLocalization.ringHom_ext (nonZeroDivisors R)
  exact RingHom.ext fun a => he a.property

set_option maxHeartbeats 900000 in
theorem trace_germ_pullback {L : Type*} [Field L] [DecidableEq L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (B : TraceAtlas W) (φ : V.Point →+ W.Point) [Finite φ.ker]
    (pull : W.FunctionField →ₐ[L] V.FunctionField)
    (hx : ∀ᶠ p in cofinite, (A.F p (pull (traceGenericX W))).coeff 0 =
      (B.F (φ p) (traceGenericX W)).coeff 0)
    (hy : ∀ᶠ p in cofinite, (A.F p (pull (traceGenericY W))).coeff 0 =
      (B.F (φ p) (traceGenericY W)).coeff 0)
    (z : W.FunctionField) :
    ∀ᶠ p in cofinite, (A.F p (pull z)).coeff 0 = (B.F (φ p) z).coeff 0 := by
  let f := (trace_function_germ A.F A.regular).comp pull.toRingHom
  let g := trace_function_germ (fun p => B.F (φ p))
    (fun w => (trace_kernel_cofinite φ).eventually (B.regular w))
  letI : IsFractionRing (Algebra.adjoin L
    ({traceGenericX W,traceGenericY W} : Set W.FunctionField)) W.FunctionField :=
    trace_generic_fraction W
  have h : f = g := by
    apply trace_germ_ext (L := L) f g (traceGenericX W) (traceGenericY W)
    · intro a
      change ((fun p => (A.F p (pull (algebraMap L W.FunctionField a))).coeff 0 :
        V.Point → L) : Germ (cofinite : Filter V.Point) L) =
        ((fun p => (B.F (φ p) (algebraMap L W.FunctionField a)).coeff 0 : V.Point → L) :
          Germ (cofinite : Filter V.Point) L)
      apply Germ.coe_eq.mpr
      filter_upwards with p
      rw [pull.commutes, (A.F p).commutes, (B.F (φ p)).commutes]
    · exact Germ.coe_eq.mpr hx
    · exact Germ.coe_eq.mpr hy
  exact Germ.coe_eq.mp (DFunLike.congr_fun h z)

end Q484.Crystal
