import Q484.JointCrystal.CurveBoxHIntegral
import Q484.JointCrystal.CurveBoxHUnit
import Q484.JointCrystal.CurveBoxHParameter
import Q484.JointCrystal.CurveBoxChordSeries

namespace Q484.JointCrystal
open PowerSeries Q484.HeightGrid
noncomputable section
set_option maxHeartbeats 3000000

variable {K V : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] [AddCommGroup V]

structure CurveBoxShort (K V : Type) [NormedField K] [AddCommGroup V] where
  x : V → K
  y : V → K
  b : V → K
  m : V → V → K
  g₂ : K
  g₃ : K
  X₀ : PowerSeries K
  Y₀ : PowerSeries K
  eqn : ∀ u, u ≠ 0 → y u ^ 2 = 4*x u ^ 3 - g₂*x u - g₃
  chord : ∀ u v, u ≠ 0 → v ≠ 0 → u ≠ v → u ≠ -v →
    x u ≠ x v ∧ y v - y u = 2*m u v*(x v - x u) ∧
    x (u+v) = m u v ^ 2 - x u - x v ∧ y (u+v) = -y u - 2*m u v*(x (u+v)-x u) ∧
    b (u+v) = b u + b v - m u v
  hx : constantCoeff X₀ = 1
  hy : constantCoeff Y₀ = 1
  curve : 4*Y₀^2 = 4*X₀^3 - C g₂*X^4*X₀ - C g₃*X^6
  ode : X * derivative X₀ = 2*X₀ - 2*Y₀
  B : ℝ
  hB : 1 ≤ B
  h₂ : ‖(2 : K)⁻¹‖ ≤ B
  hX : ∀ n, ‖coeff n X₀‖ ≤ B^n
  hY : ∀ n, ‖coeff n Y₀‖ ≤ B^n
  bound : ∀ u, u ≠ 0 → ‖x u‖ ≤ B ∧ ‖y u‖ ≤ B ∧ ‖b u‖ ≤ B

namespace CurveBoxShort
variable (D : CurveBoxShort K V)

def a (u : V) := hUnit (C (D.y u)*hRInv D.Y₀) (C (D.x u)*hQInv D.X₀)

theorem unitData (u : V) (hu : u ≠ 0) :
    constantCoeff (D.a u) = -1 ∧ (∀ n, ‖coeff n (D.a u)‖ ≤ D.B^n) ∧
      D.a u * (1-C (D.x u)*hQInv D.X₀) = -(1-C (D.y u)*hRInv D.Y₀) := by
  obtain ⟨_,ha,_,hb,hc⟩ := curveBoxHUnit (D.x u) (D.y u) D.hx D.hy D.hB D.h₂
    D.hX D.hY (D.bound u hu).1 (D.bound u hu).2.1
  exact ⟨ha,hb,hc⟩

def series (t : K) (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖)
    (ht : 2*(D.B/r/r)*‖t‖ < 1) : CurveBoxHSeries K V := by
  have hdata := curveBoxHUnit (0 : K) 0 D.hx D.hy D.hB D.h₂ D.hX D.hY
    (by rw [norm_zero]; exact zero_le_one.trans D.hB)
    (by rw [norm_zero]; exact zero_le_one.trans D.hB)
  refine curveBoxHIntegral _ D.a D.b D.m t D.B r hdata.1 (fun u h => (D.unitData u h).1)
    (fun u v h k e f => (D.chord u v h k e f).2.2.2.2) ?_ (zero_le_one.trans D.hB)
    hr hr₁ hfac hdata.2.2.1 (fun u h => (D.unitData u h).2.1) (fun u h => (D.bound u h).2.2) ht
  intro u v h k e f
  obtain ⟨hne,hm,hx,hy,_⟩ := D.chord u v h k e f
  obtain ⟨hq,hr',he,hdq,hdr,hs⟩ := curveBoxHParameter D.g₂ D.g₃ D.X₀ D.Y₀ D.hx D.hy D.curve D.ode
  rw [← mul_assoc X D.X₀]
  exact curveBoxChordSeries _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (D.eqn u h) (D.eqn v k)
    hne hm hx hy hq hr' hQInv_zero he hdq hdr hs (D.unitData u h).2.2
    (D.unitData v k).2.2 (D.unitData (u+v) (fun eq => f (eq_neg_of_add_eq_zero_left eq))).2.2

end CurveBoxShort
end
end Q484.JointCrystal

