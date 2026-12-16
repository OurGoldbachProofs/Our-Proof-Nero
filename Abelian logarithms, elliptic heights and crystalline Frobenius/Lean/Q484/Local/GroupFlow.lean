import Q484.Local.FlowDisk
import Q484.Local.FlowFamily

open AlgebraicGeometry CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] chartAlgebra

set_option maxHeartbeats 800000 in
theorem groupFlow (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e : fieldSource K ⟶ A} (C : RegularChart A e ρ) (hC : IsAffineOpen C.U)
    (he : e = 1) (v : lieSpace A e)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (w : ρ → ℝ) (hw : ∀ i, 0 < w i) (h0 : ∀ i, ‖C.evalK e C.he i‖ ≤ w i)
    (gen : ∀ f : Γ(A.left, C.U), ∃ P : MvPolynomial ρ K, MvPolynomial.aeval C.coord P = f) :
    ∃ (F : Γ(A.left, C.U) →ₐ[K] DualNumber Γ(A.left, C.U)) (r : ℝ)
      (a : K → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U}),
      (Spec.map (CommRingCat.ofHom F.toRingHom) ≫ hC.fromSpec =
        (dualTranslate (affineChartPoint C hC) (tangentOver v)).left) ∧
      0 < r ∧ a 0 = ⟨e, C.he⟩ ∧
      (∀ x y : K, ‖x‖ < r → ‖y‖ < r →
        (a (x+y)).val = (a x).val * (a y).val) ∧
      ∀ f, HasFPowerSeriesOnBall (fun z => chartEvaluation C (a z).1 (a z).2 f)
        (FormalMultilinearSeries.ofScalars K (fun n : ℕ =>
          chartEvaluation C e C.he ((fun s => (F s).snd)^[n] f) * (n.factorial : K)⁻¹))
        0 (ENNReal.ofReal r) := by
  obtain ⟨F, hf, hz⟩ := dualGroupSections C hC (tangentOver v) (tangentOver_zero v he)
  let d := dualDerivative F hz
  have hl (a b : Γ(A.left, C.U)) : d (a*b) = d a * b + a * d b := by
    rw [d.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]
  obtain ⟨r, hr, flow⟩ := regularFlowFamily p C hC ultra w hw gen
    d.toLinearMap.toAddMonoidHom (fun k => d.map_algebraMap k) hl
  obtain ⟨a, ha0, ha, sa⟩ := flow e C.he h0
  refine ⟨F, r, a, hf, hr, ha0, ?_, sa⟩
  intro x y hx hy
  let g := Additive.ofMul (a x).val
  have hbase : e ≫ pointTranslation g = (a x).val := by
    have eq : e = (0 : schemePoints A (fieldSource K)).toMul := he
    exact (congrArg (fun q : fieldSource K ⟶ A => q ≫ pointTranslation g) eq).trans
      ((pointTranslation_apply g 0).trans (congrArg Additive.toMul (add_zero g)))
  have hm : pointSupport A (e ≫ pointTranslation g) ∈ C.U := by
    rw [hbase]
    exact (a x).property
  have eqeval := flowEvalCongr C _ _ hm (a x).property hbase
  have bound : ∀ i, ‖C.evalK (e ≫ pointTranslation g) hm i‖ ≤ w i := by
    intro i
    change ‖chartEvaluation C (e ≫ pointTranslation g) hm (C.coord i)‖ ≤ w i
    rw [eqeval]
    exact (ha x hx).1 i
  obtain ⟨b, _, hb, sb⟩ := flow _ hm bound
  have trans := translateFullFlow C hC C hC p he v ultra g hm F hf F hf a b hr
    (fun f => ⟨_, sa f⟩) (fun f => ⟨_, sb f⟩)
    (fun z h => (ha z h).2.1) (fun z h => (hb z h).2.1) y hy
  have eq : b y = a (x+y) := by
    apply chartEvaluation_injective C hC
    apply AlgHom.ext
    intro f
    have hxy := (ultra x y).trans_lt (max_lt hx hy)
    rw [(hb y hy).2.1, eqeval, (ha x hx).2.2 y hy, add_comm y x, (ha (x+y) hxy).2.1]
  rw [← eq, trans]
  exact pointTranslation_apply g (Additive.ofMul (a y).val)

end Q484.Local

