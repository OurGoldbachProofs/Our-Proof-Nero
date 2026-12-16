import Q484.JointCrystal.CurveBoxSlopeAvoid
import Q484.JointCrystal.CurveBoxShiftEvaluate
import Q484.JointCrystal.CurveBoxShortGerm
import Q484.JointCrystal.CurveBoxMarkedGerm

namespace Q484.JointCrystal.CurveBoxShort
open Q484.Crystal Q484.HeightGrid Q484.Signed PowerSeries Filter Topology
set_option maxHeartbeats 2500000

variable {K V : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [AddCommGroup V]
    (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [ell : W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)

include alg ell h₁ h₃ ht hX hY in
theorem sigmaChordEval (P : W.Point) :
    ∀ᶠ q : K in 𝓝[≠] 0, SeriesValue q
      (D.shiftA (affineCoords W P false) (2*affineCoords W P true))
      (hValue d.t q * curveBoxSlope W P (d.germPoint q)) := by
  let B := max D.B (max ‖affineCoords W P false‖ ‖2*affineCoords W P true‖)
  have le : D.B ≤ B := le_max_left _ _
  have hb := zero_le_one.trans D.hB
  let E : CurveBoxShort K V := { D with
    B := B
    hB := D.hB.trans le
    h₂ := D.h₂.trans le
    hX := fun n => (D.hX n).trans (pow_le_pow_left₀ hb le n)
    hY := fun n => (D.hY n).trans (pow_le_pow_left₀ hb le n)
    bound := fun u hu => ⟨(D.bound u hu).1.trans le, (D.bound u hu).2.1.trans le,
      (D.bound u hu).2.2.trans le⟩ }
  have bd : ‖affineCoords W P false‖ ≤ E.B ∧ ‖2*affineCoords W P true‖ ≤ E.B :=
    ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨_,_,_,ha,_⟩ := curveBoxHUnit _ _ E.hx E.hy E.hB E.h₂ E.hX E.hY bd.1 bd.2
  obtain ⟨_,nx,_,tx,_⟩ := D.shortGerm p d h₁ h₃ ht hX hY
  have small : ∀ᶠ q : K in 𝓝 0, E.B * ‖q‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  filter_upwards [curveBoxMarkedGerm p d h₁ h₃, curveBoxSlopeAvoid W d.germPoint nx tx P,
    small.filter_mono nhdsWithin_le_nhds,
    show ∀ᶠ q : K in 𝓝[≠] 0, q ≠ 0 from self_mem_nhdsWithin] with q h ne hq nz
  have hs := hValue_summable (A := 1)
    (P := D.shiftA (affineCoords W P false) (2*affineCoords W P true))
    (fun n => by rw [one_mul]; exact ha n) (zero_le_one.trans E.hB) hq
  have ev := E.shiftEvaluate d ht hX hY hq nz _ h.2.1 h.2.2 _ _ 0 bd ne.symm
  rw [shiftFactor,map_zero,mul_zero,zero_add,zero_add,neg_mul] at ev
  have hn (a : PowerSeries K) : hValue (-a) q = -hValue a q := by
    simp only [hValue,map_neg,neg_mul,tsum_neg]
  rw [hn,neg_inj] at ev
  simp only [← mul_sub,mul_div_mul_left _ _ (show (2 : K) ≠ 0 by norm_num)] at ev
  refine ⟨?_,hs⟩
  rw [curveBoxSlope_comm W P (d.germPoint q)]
  have hv : hValue (D.shiftA (affineCoords W P false) (2*affineCoords W P true)) q =
    hValue d.t q * curveBoxSlope W (d.germPoint q) P := ev
  rw [← hv]
  exact hs.of_norm.hasSum

end Q484.JointCrystal.CurveBoxShort
