import Q484.AddChange.RowLocal
import Q484.AddChange.Canonical
import Q484.AddChange.Weighted

open NumberField Filter Q484.Main
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
variable {K I D : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V)

variable [Fintype I] [NumberField K] [Finite D] (f : D → Γ(E.total.left,V))

include he hV in
theorem row_height (R : E.points) (hsil : SilvermanHeight (K := K) A) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (Y : E.ambientPoints F) (n j : ℕ), 0 < n → j ≤ n →
      n • Y = j • restrictPoints E.total (fieldPointArrow K F) R →
      (E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i →
      ∃ (hb : Y.toMul.left (⊥ : PrimeSpectrum F) ∈ V)
        (a : FinitePlace F → ℝ) (b : InfinitePlace F → ℝ),
        (∀ v, 0 ≤ a v) ∧ (∀ v, 0 ≤ b v) ∧
        (∀ (v : FinitePlace F) k, v (ambientEval V Y.toMul hb (f k)) ≤ Real.exp (a v)) ∧
        (∀ (v : InfinitePlace F) k, ‖v.embedding (ambientEval V Y.toMul hb (f k))‖ ≤ Real.exp (b v)) ∧
        ∀ r, coefficientCost r a b ≤ C * (1 + Real.log n) := by
  obtain ⟨M,d,C,hM,hd,hC,hl⟩ := rowLocal E e he i V hV f R
  obtain ⟨H,hH,hp⟩ := bounded_projection E e he i R hsil
  have hm := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast (show 1 ≤ M from hM))
  let B := Real.log M + C + d * (H + Real.log M)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B+d,add_nonneg hB hd,?_⟩
  intro F _ _ _ Y n j hn hj hY hy
  have hb : Y.toMul.left (⊥ : PrimeSpectrum F) ∈ V := hV hy
  let x := pivotRatios e i (E.project _ Y) hy
  let u := fun v : FinitePlace F => logSize x v.1
  let w := fun v : InfinitePlace F => logSize x v.1
  obtain ⟨hf,ha⟩ := hl F Y n j hn hj hY hy hb
  refine ⟨hb,fun v => Real.log ((v (M:F))⁻¹) + d * (u v +
      (Real.log ((v (M:F))⁻¹) + Real.log ((v (n:F))⁻¹))), fun v => C + d * w v,
    fun v => add_nonneg (integerLog_nonneg M v) (mul_nonneg hd
      (add_nonneg (logSize_nonneg x v.1) (add_nonneg (integerLog_nonneg M v)
        (integerLog_nonneg n v)))),
    fun v => add_nonneg hC (mul_nonneg hd (logSize_nonneg x v.1)),hf,ha,?_⟩
  intro r
  refine (weighted r u w M n hM hn d C hd).trans ?_
  have hcost : coefficientCost r u w ≤ H :=
    (cost_le_affineHeight x r).trans (hp F Y n j hn hj hY hy)
  have hn' := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n from hn))
  have hmul := mul_le_mul_of_nonneg_left hcost hd
  have hbmul := mul_nonneg hB hn'
  unfold B at *
  linarith

end Q484.AddChange

