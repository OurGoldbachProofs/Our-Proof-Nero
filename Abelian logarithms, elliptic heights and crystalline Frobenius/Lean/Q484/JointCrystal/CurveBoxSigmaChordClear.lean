import Q484.Signed.SigmaPointValue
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

private theorem chordClearScalar (x y a b g f : K) (na : a ≠ 0) (nb : 2*b ≠ 0)
    (ne : x ≠ a) (eq : (2*y*(2*b)⁻¹-1)*g = (1-x*a⁻¹)*f) :
    (-2*a/(2*b))*((y-b)/(x-a))*g = f := by
  have nz := sub_ne_zero.mpr ne
  have bn := (mul_ne_zero_iff.mp nb).2
  field_simp at eq ⊢
  linear_combination -eq

private theorem chordClearSub {q a b : K} {M N : PowerSeries K}
    (hm : SeriesValue q M a) (hn : SeriesValue q N b) : SeriesValue q (M-N) (a-b) := by
  simpa only [map_neg,map_one,neg_one_mul,sub_eq_add_neg] using
    hm.add ((SeriesValue.const q (-1)).mul hn)

include alg ell h₁ h₃ ht hX hY in
theorem sigmaChordClear :
    ∀ᶠ q : K in 𝓝[≠] 0, ∀ P : W.Point,
      affineCoords W P false ≠ affineCoords W (d.germPoint q) false →
      ∀ (G F : PowerSeries K) (g f : K),
      D.shiftA (affineCoords W P false) (2*affineCoords W P true) * G = F →
      SeriesValue q G g → SeriesValue q F f →
      hValue d.t q * curveBoxSlope W P (d.germPoint q) * g = f := by
  have small : ∀ᶠ q : K in 𝓝 0, D.B * ‖q‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  obtain ⟨_,hq,hr⟩ := hParameter_bound D.hx D.hy D.hB D.h₂ D.hX D.hY
  filter_upwards [D.shortGermCoords p d h₁ h₃ ht hX hY,
    small.filter_mono nhdsWithin_le_nhds] with q coords hq'
  obtain ⟨_,na,nb,ea,eb,es⟩ := coords
  intro P ne G F g f eq sg sf
  rw [← es,curveBoxSlope]
  apply chordClearScalar _ _ _ _ _ _ na nb ne
  rw [ea,eb]
  have ev {M : PowerSeries K} (hm : ∀ n, ‖coeff n M‖ ≤ D.B^n) :
      SeriesValue q M (hValue M q) := by
    have h := hValue_summable (P := M) (A := 1) (fun n => by simpa using hm n)
      (zero_le_one.trans D.hB) hq'
    exact ⟨h.of_norm.hasSum,h⟩
  have one : SeriesValue q 1 (1 : K) := by simpa using SeriesValue.const q (1 : K)
  apply ((chordClearSub ((SeriesValue.const q (2*affineCoords W P true)).mul
    (ev hr)) one).mul sg).unique_of_eq
      ((chordClearSub one ((SeriesValue.const q (affineCoords W P false)).mul (ev hq))).mul sf)
  rw [← eq,← mul_assoc,mul_comm _ (D.shiftA _ _),shiftA,curveBoxHUnit_identity,neg_sub]

end Q484.JointCrystal.CurveBoxShort
