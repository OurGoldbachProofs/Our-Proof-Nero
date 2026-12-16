import Q484.Signed.SigmaBernardiIsogeny
import Q484.Crystal.TraceRationalPullback
import Q484.Crystal.TraceSlopeCoordinate

namespace Q484.Signed
open Q484.Crystal Filter WeierstrassCurve.Affine
open scoped Classical

variable {K : Type} [Field K] [DecidableEq K]

theorem cm_fibre_eval (V : WeierstrassCurve.Affine K) [V.IsElliptic]
    (F : Subfield K) (A : TraceAtlas V) (x : V.FunctionField)
    (hx : letI := Algebra.compHom V.FunctionField (algebraMap F K)
          x ∈ IntermediateField.adjoin F ({traceGenericX V,traceGenericY V} : Set V.FunctionField)) :
    ∀ᶠ P in cofinite, (∀ b, affineCoords V P b ∈ F) → (A.F P x).coeff 0 ∈ F := by
  letI := Algebra.compHom V.FunctionField (algebraMap F K)
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz =>
    filter_upwards [trace_atlas_eval A] with P hp h
    rcases Set.mem_insert_iff.mp hz with e | e
    · rw [e,hp.1]
      exact h false
    rw [Set.mem_singleton_iff.mp e,hp.2]
    exact h true
  | algebraMap c =>
    filter_upwards with P _
    change (A.F P (algebraMap K V.FunctionField (c : K))).coeff 0 ∈ F
    rw [(A.F P).commutes,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,
      HahnSeries.coeff_single_same]
    exact c.property
  | add a b _ _ ha hb =>
    filter_upwards [ha,hb] with P ma mb hp
    rw [map_add,HahnSeries.coeff_add]
    exact F.add_mem (ma hp) (mb hp)
  | mul a b _ _ ha hb =>
    filter_upwards [ha,hb,A.regular a,A.regular b] with P ma mb ra rb hp
    rw [map_mul,trace_coeff_zero_mul _ _ ra rb]
    exact F.mul_mem (ma hp) (mb hp)
  | inv a _ ha =>
    by_cases h : a = 0
    · simp [h]
    filter_upwards [ha,A.regular a,A.regular a⁻¹] with P ma ra ri hp
    have e := trace_coeff_zero_mul _ _ ra ri
    rw [← map_mul,mul_inv_cancel₀ h,map_one] at e
    have he : (A.F P a).coeff 0 * (A.F P a⁻¹).coeff 0 = 1 := by simpa using e.symm
    have hn : (A.F P a).coeff 0 ≠ 0 := left_ne_zero_of_mul_eq_one he
    rw [show (A.F P a⁻¹).coeff 0 = ((A.F P a).coeff 0)⁻¹ from
      mul_left_cancel₀ hn (he.trans (mul_inv_cancel₀ hn).symm)]
    exact F.inv_mem (ma hp)

theorem cm_fibre_avoid_double [IsAlgClosed K] (V : WeierstrassCurve.Affine K)
    [V.IsElliptic] (B : V.Point) :
    ∀ᶠ P in cofinite, P + P ≠ B := by
  let m : V.Point →+ V.Point :=
    { toFun := fun x => x+x
      map_zero' := zero_add _
      map_add' := fun x y => by abel }
  have avoid : ∀ᶠ P in cofinite, m P ≠ 0 := by
    filter_upwards [trace_no_two_torsion V 0] with P hp
    change P + P ≠ 0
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
  have hk : Set.Finite (m.ker : Set V.Point) := avoid.subset (fun _ h e => e h)
  haveI : Finite m.ker := hk
  exact (trace_kernel_cofinite m).eventually
    (show ∀ᶠ P in cofinite, P ≠ B from eventually_cofinite.mpr (by simp))

end Q484.Signed
