import Q484.JointCrystal.CurveBoxHEval
import Q484.JointCrystal.CurveBoxHNonzero
import Q484.JointCrystal.CurveBoxCocycleSum

namespace Q484.JointCrystal
open PowerSeries Q484.Height Q484.HeightGrid
noncomputable section
set_option maxHeartbeats 2500000

variable {K V : Type} [NormedField K] [CharZero K] [CompleteSpace K] [AddCommGroup V]

structure CurveBoxHSeries (K V : Type) [NormedField K] [AddCommGroup V] where
  s : PowerSeries K
  H : V → PowerSeries K
  a : V → PowerSeries K
  b : V → K
  m : V → V → K
  q : K
  A : ℝ
  B : ℝ
  hs : s ≠ 0
  hs₀ : constantCoeff s = 0
  ha : ∀ z, z ≠ 0 → constantCoeff (a z) = -1
  h₀ : ∀ z, z ≠ 0 → constantCoeff (H z) = 1
  hd : ∀ z, z ≠ 0 → s * derivative (H z) = (derivative s - s * C (b z) + a z) * H z
  hb : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y → b (x+y) = b x + b y - m x y
  hR : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
    s * derivative (-(s * C (m x y) + a (x+y))) =
      (derivative s + a x + a y - s * C (m x y) - a (x+y)) * (-(s * C (m x y) + a (x+y)))
  hH : ∀ z, z ≠ 0 → ∀ n, ‖(H z).coeff n‖ ≤ A * B^n
  hbound : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
    ∀ n, ‖(-(s * C (m x y) + a (x+y))).coeff n‖ ≤ A * B^n
  hA : 1 ≤ A
  hB : 0 ≤ B
  hq : (A+1)*B*‖q‖ < 1

def CurveBoxHSeries.value (F : CurveBoxHSeries K V) (x : V) := hValue (F.H x) F.q
def CurveBoxHSeries.factor (F : CurveBoxHSeries K V) (x y : V) :=
  (hValue (-(F.s * C (F.m x y) + F.a (x+y))) F.q)⁻¹

theorem CurveBoxHSeries.nonzero (F : CurveBoxHSeries K V) (x : V) (hx : x ≠ 0) :
    F.value x ≠ 0 :=
  curveBoxHNonzero (F.h₀ x hx) (F.hH x hx) F.hA F.hB F.hq

theorem CurveBoxHSeries.cocycle (F : CurveBoxHSeries K V) (x y : V)
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) (hop : x ≠ -y) :
    poincareCocycle F.value x y = F.factor x y := by
  have hz : x + y ≠ 0 := fun e => hop (eq_neg_of_add_eq_zero_left e)
  have hq : F.B * ‖F.q‖ < 1 :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left F.hB (by linarith [F.hA] : 1 ≤ F.A+1))
      (norm_nonneg F.q)).trans_lt F.hq
  exact curveBoxHEval x y F.s F.a F.H F.b (F.m x y) F.q F.A F.B F.hs F.hs₀
    (F.ha _ hz) F.h₀ hx hy hz (F.hb x y hx hy hne hop) F.hd (F.hR x y hx hy hne hop)
    F.hH (F.hbound x y hx hy hne hop) F.hB hq F.nonzero

theorem curveBoxHSection {I J E A : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [AddCommGroup A]
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (β : killedBy N A ≃+ ZMod N × ZMod N) (p : E →+ (I → A))
    (coord : I → E → J → K) (F : I → J → CurveBoxHSeries K (killedBy N A))
    (chart : ∀ i (x : killedBy N A), x ≠ 0 → ∀ z : J → K, (∀ j, z j ≠ 0) →
      ∃! y : E, p y = Pi.single i x.val ∧ ∀ j, coord i y j = z j)
    (law : ∀ i (x y : killedBy N A), x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
      ∀ u v : E, p u = Pi.single i x.val → p v = Pi.single i y.val → ∀ j,
      coord i (u + v) j = coord i u j * coord i v j * (F i j).factor x y) :
    ∃ s : I → killedBy N A →+ E,
      (∀ i x, p (s i x) = Pi.single i x.val) ∧
      (∀ i x, x ≠ 0 → ∀ j, coord i (s i x) j = (F i j).value x) ∧
      ∀ y, torsionProjection N p (curveBoxSectionSum N s y) = y := by
  apply curveBoxCocycleSum N hN β p coord (fun i j => (F i j).value)
    (fun i j => (F i j).nonzero) chart
  intro i x y hx hy hn ho u v hu hv j
  rw [(F i j).cocycle x y hx hy hn ho]
  exact law i x y hx hy hn ho u v hu hv j

end
end Q484.JointCrystal
