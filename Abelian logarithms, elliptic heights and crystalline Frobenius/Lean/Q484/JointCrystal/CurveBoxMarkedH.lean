import Q484.JointCrystal.CurveBoxMixedValue
import Q484.JointCrystal.CurveBoxShiftContinuation
import Q484.JointCrystal.CurveBoxShortChord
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
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)

include alg ell h₁ h₂ h₃ ht hX hY in
theorem markedH {t : K} (hu : D.B*‖t‖ < 1) (hu₀ : t ≠ 0)
    (hq : d.germPoint t ≠ 0)
    (hqx : affineCoords W (d.germPoint t) false = hValue d.t t / hValue d.w t)
    (hqy : affineCoords W (d.germPoint t) true = -1 / hValue d.w t)
    (P U : W.Point) (hp : P ≠ 0) (hn : U ≠ 0)
    (pu : affineCoords W P false ≠ affineCoords W U false)
    (pq : affineCoords W P false ≠ affineCoords W (d.germPoint t) false)
    (uq : U ≠ -d.germPoint t)
    (sep : affineCoords W P false ≠ affineCoords W (U+d.germPoint t) false)
    (sum : affineCoords W (P+U) false ≠ affineCoords W (d.germPoint t) false)
    (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    (hne : P ≠ U) (hop : P ≠ -U)
    (b₁ b₂ b₃ : K) (hb : b₃ = b₁+b₂-curveBoxSlope W P U)
    (hbound : ‖affineCoords W (P+U) false‖ ≤ D.B ∧ ‖2*affineCoords W (P+U) true‖ ≤ D.B ∧ ‖b₃‖ ≤ D.B)
    (hbase : ‖affineCoords W P false‖ ≤ D.B ∧ ‖2*affineCoords W P true‖ ≤ D.B ∧ ‖b₁‖ ≤ D.B)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖)
    (hsmall : (D.B/r/r)*‖t‖ < 1)
    (c : W.Point → K) (frame : CurveBoxRegularFrame U (d.germPoint t) (hValue d.t t) d.germPoint c)
    (v₀ : K) (law : hValue (D.shiftH (affineCoords W (P+U) false) (2*affineCoords W (P+U) true) b₃) t =
      hValue (D.shiftH (affineCoords W P false) (2*affineCoords W P true) b₁) t * v₀ * c P) :
    SeriesValue t (D.shiftH (affineCoords W U false) (2*affineCoords W U true) b₂) v₀ := by
  have mul := D.shiftMixedValue p d h₁ h₂ h₃ ht hX hY hu hu₀ hq hqx hqy
    P U hp hn pu pq uq sep sum ⟨hbound.1,hbound.2.1⟩ c frame
  obtain ⟨_,hm,hx,hy⟩ := curveBoxShortChord W h₁ h₂ h₃ P U hp hn hne hop
  have he (R : W.Point) (h : R ≠ 0) : (2*affineCoords W R true)^2 =
      4*(affineCoords W R false)^3-D.g₂*affineCoords W R false-D.g₃ := by
    rw [hg₂,hg₃]
    exact curveBoxShortEqn W h₁ h₂ h₃ R h
  obtain ⟨bd,eq⟩ := D.shiftContinuation (he P hp) (he U hn) pu hm hx hy hb
    hr hr₁ hfac hsmall hbase hbound
  unfold curveBoxSlope at mul
  rw [law,mul_comm _ (_ * c P),mul_assoc, mul] at eq
  rw [mul_one] at eq
  have e := mul_left_cancel₀ (D.shiftValueData hr hr₁ hfac hsmall hbase).1 eq
  have hB := zero_le_one.trans D.hB
  have h := hValue_summable bd (by positivity) hsmall
  rw [← e]
  exact ⟨h.of_norm.hasSum,h⟩

end Q484.JointCrystal.CurveBoxShort

