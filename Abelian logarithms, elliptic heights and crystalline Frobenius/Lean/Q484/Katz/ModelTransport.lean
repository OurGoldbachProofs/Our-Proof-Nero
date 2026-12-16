import Q484.Katz.Geometric
import Q484.Katz.OrdinarySep
import Q484.Katz.Physical

namespace Q484.Katz.ModelData
open Q484.Crystal

variable {F K : Type} [Field F] [NormedField K] [CharZero F] [CharZero K]
  [DecidableEq K] [Algebra F K] [IsUltrametricDist K] [IsAlgClosed K]
  (G : ModelData F K)

def alternating (v w : Fin 2 → K) : K := v 0 * w 1 - v 1 * w 0

def compatible (W : WeierstrassCurve K) : Prop :=
  (∀ v w : Fin 2 → K, alternating ((G.comparison W).mulVec v)
    ((G.comparison W).mulVec w) = alternating v w) ∧
  ∀ v : Fin 2 → K, (G.comparison W).mulVec ((G.frobenius W).mulVec v) =
    ((G.lift W).map (algebraMap F K)).mulVec ((G.comparison W).mulVec v)

theorem comparison_det {W : WeierstrassCurve K} (h : G.compatible W) :
    (G.comparison W).det = 1 := by
  have e := h.1 ![1,0] ![0,1]
  simpa [alternating,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    Matrix.det_fin_two,mul_comm] using e

theorem intertwining {W : WeierstrassCurve K} (h : G.compatible W) :
    G.frobenius W = (G.comparison W)⁻¹ * (G.lift W).map (algebraMap F K) *
      G.comparison W := by
  have hu : IsUnit (G.comparison W).det := by
    rw [G.comparison_det h]; exact isUnit_one
  have e : G.comparison W * G.frobenius W =
      (G.lift W).map (algebraMap F K) * G.comparison W := by
    ext i j
    fin_cases j
    · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.mul_apply] using
        congrFun (h.2 ![1,0]) i
    · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.mul_apply] using
        congrFun (h.2 ![0,1]) i
  rw [mul_assoc,← e,← mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mul]

theorem transported
    (h : ∀ x y, G.family.admissible x y → G.compatible (shortModel x y)) :
    G.family.transport := by
  intro x y ha
  have hc := h x y ha
  have hb := G.comparison_det hc
  have eq := G.intertwining hc
  refine ⟨hb,eq,?_⟩
  have hu : IsUnit (G.comparison (shortModel x y)).det := by rw [hb]; exact isUnit_one
  have ho : G.ordinary (shortModel x y) := ha.2.2.2.1
  have sep := matrix_ordinary_sep ho.2.2.1 ho.2.2.2
  rw [eq,Matrix.trace_mul_comm _ (G.comparison (shortModel x y)),← mul_assoc,
    Matrix.mul_nonsing_inv _ hu,one_mul] at sep
  simpa [Matrix.det_mul,Matrix.det_nonsing_inv,hb,family] using sep

end Q484.Katz.ModelData
