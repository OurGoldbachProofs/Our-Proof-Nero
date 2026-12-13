import SymAverageConditional
open MeasureTheory Set
namespace Sym.Average
noncomputable section
variable {Ω K : Type*} [MeasurableSpace Ω] [AddCommGroup K] [MeasurableSpace K]
    [MeasurableAdd K] (P : Measure Ω) [IsFiniteMeasure P] {z : Ω → K}
    {μ : Measure K} [IsFiniteMeasure μ] {B : Set Ω}

theorem integral_transfer (hz : MeasurePreserving z P μ) (A : Set Ω) (hB : MeasurableSet B)
    (C : Set Ω) (T : ℤ → Ω → Ω) (a : K) (n : ℕ)
    (hm : ∀ᵐ x ∂P, z (T (-(n : ℤ)) x) = z x + (-(n : ℤ)) • a)
    (hp : ∀ᵐ x ∂P, z (T (n : ℤ) x) = z x + (n : ℤ) • a) :
    (∫ x, proj P z A (z (T (-(n : ℤ)) x)) * B.indicator (fun _ => (1 : ℝ)) x *
      proj P z C (z (T (n : ℤ) x)) ∂P) =
    ∫ y, proj P z A (y - n • a) * proj P z B y * proj P z C (y + n • a) ∂μ := by
  let f := fun y : K => proj P z A (y - n • a) * proj P z C (y + n • a)
  have hf : Measurable f := by
    unfold f
    simp only [sub_eq_add_neg]
    exact ((proj_measurable P z A).comp (measurable_id.add_const _)).mul
      ((proj_measurable P z C).comp (measurable_id.add_const _))
  refine Eq.trans ?_ ((integral_mul_proj P hz hB f hf).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hm,hp] with x hx hy
    simp only [hx,hy,neg_smul,natCast_zsmul,sub_eq_add_neg,f]
    ring
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by unfold f; ring
#print axioms integral_transfer
end
end Sym.Average
