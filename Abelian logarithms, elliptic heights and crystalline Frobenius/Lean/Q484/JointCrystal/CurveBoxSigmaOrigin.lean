import Q484.JointCrystal.CurveBoxSigmaChordEval
import Q484.JointCrystal.CurveBoxSigmaChord
import Q484.JointCrystal.CurveBoxSigmaTaylor

namespace Q484.JointCrystal.CurveBoxShort
open Q484.Crystal Q484.HeightGrid Q484.Signed PowerSeries Filter Topology
set_option maxHeartbeats 3600000

variable {K V : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [AddCommGroup V]
    (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [ell : W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)

include alg ell h₁ h₃ ht hX hY in
theorem sigmaOrigin :
    ∀ᶠ q : K in 𝓝[≠] 0, SeriesValue q (hParameter D.X₀ D.Y₀) (hValue d.t q) ∧
      SeriesValue q D.X₀ (q^2*affineCoords W (d.germPoint q) false) := by
  have small : ∀ᶠ q : K in 𝓝 0, D.B*‖q‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,curveBoxMarkedGerm p d h₁ h₃,
    show ∀ᶠ q : K in 𝓝[≠] 0, q ≠ 0 from self_mem_nhdsWithin] with q hq h nq
  have value (F : PowerSeries K) (hF : ∀ n, ‖coeff n F‖ ≤ D.B^n) :
      SeriesValue q F (hValue F q) := by
    have a := hValue_summable (A := 1) (fun n => by simpa using hF n)
      (zero_le_one.trans D.hB) hq (P := F)
    exact ⟨a.of_norm.hasSum,a⟩
  obtain ⟨hs,hQ,_⟩ := hParameter_bound D.hx D.hy D.hB D.h₂ D.hX D.hY
  rw [ht] at hs ⊢
  refine ⟨value _ hs,?_⟩
  have x := value _ D.hX
  have eq := ((value _ hQ).mul x).unique_of_eq (SeriesValue.X_pow q 2)
    (hParameter_identities D.hx D.hy).2.1
  have ex : affineCoords W (d.germPoint q) false = (hValue (hQInv D.X₀) q)⁻¹ := by
    rw [(D.shortEvaluate d ht hX hY hq).1,inv_div,h.2.1]
  rw [ex,← eq,mul_comm (hValue (hQInv D.X₀) q),mul_assoc,
    mul_inv_cancel₀ (D.shortPoint nq hq).1,mul_one]
  exact x

end Q484.JointCrystal.CurveBoxShort
