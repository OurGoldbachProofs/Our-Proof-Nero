import Q484.Crystal.TraceRationalFinite
import Q484.Crystal.TraceMultiply
import Q484.Crystal.TraceSurjective
import Q484.Crystal.TraceNoTwoTorsion

namespace Q484.Crystal
open WeierstrassCurve.Affine Filter

variable {L O : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L] [Ring O]

theorem trace_two_surjective_auto (V : WeierstrassCurve.Affine L) [V.IsElliptic] :
    Function.Surjective (fun x : V.Point => (2 : ℕ) • x) := by
  classical
  obtain ⟨A⟩ := trace_atlas V
  let m : V.Point →+ V.Point :=
    { toFun := fun x => (2 : ℕ) • x
      map_zero' := smul_zero 2
      map_add' := fun x y => smul_add 2 x y }
  have hm : ∀ x, m x = (2 : ℕ) • x := fun _ => rfl
  have avoid : ∀ᶠ P in cofinite, m P ≠ 0 := by
    filter_upwards [trace_no_two_torsion V 0] with P hp
    rw [hm,two_nsmul]
    cases P with
    | zero => exact (hp.1 rfl).elim
    | some x y h =>
      have ne : y ≠ V.negY x y := by
        intro e
        apply hp.2.2
        change 2*y + V.a₁*x + V.a₃ = 0
        unfold WeierstrassCurve.Affine.negY at e
        linear_combination e
      rw [Point.add_some (fun t => ne t.2)]
      exact Point.some_ne_zero _
  change Set.Finite {P | ¬ m P ≠ 0} at avoid
  have hk : Set.Finite (m.ker : Set V.Point) :=
    avoid.subset (fun _ h e => e h)
  haveI : Finite m.ker := hk
  obtain ⟨f,ev⟩ := trace_multiply_eval A 2 m hm
  exact trace_surjective A A m f ev

theorem trace_end_law_of_rational_auto {V : WeierstrassCurve.Affine L} [V.IsElliptic]
    (ρ : O →+* AddMonoid.End V.Point) (faithful : Function.Injective ρ)
    (image : ∀ φ : V.Point →+ V.Point, TraceRationalMap φ ↔ ∃ z, ρ z = φ) :
    TraceEndLaw V ρ :=
  trace_end_law_of_rational_two ρ faithful (trace_two_surjective_auto V) image

end Q484.Crystal
