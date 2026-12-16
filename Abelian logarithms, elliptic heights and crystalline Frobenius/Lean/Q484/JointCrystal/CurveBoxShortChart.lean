import Q484.JointCrystal.CurveBoxShort
import Q484.HeightGrid.HChartEquation

namespace Q484.JointCrystal
open PowerSeries Q484.HeightGrid Q484.Signed
set_option maxHeartbeats 2400000

variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E : WeierstrassCurve K} {v : PowerSeries K} (d : SigmaFormalChart E v)
    (g₂ g₃ : K) (h₂ : E.a₂ = 0) (h₄ : 4*E.a₄ = -g₂) (h₆ : 4*E.a₆ = -g₃)

include p h₂ h₄ h₆ in
theorem curveBoxShortChartUniform :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ {V : Type} [AddCommGroup V]
      (x y b : V → K) (m : V → V → K) (B : ℝ),
      (∀ u, u ≠ 0 → y u ^ 2 = 4*x u ^ 3 - g₂*x u - g₃) →
      (∀ u v, u ≠ 0 → v ≠ 0 → u ≠ v → u ≠ -v →
        x u ≠ x v ∧ y v - y u = 2*m u v*(x v - x u) ∧
        x (u+v) = m u v ^ 2 - x u - x v ∧ y (u+v) = -y u - 2*m u v*(x (u+v)-x u) ∧
        b (u+v) = b u + b v - m u v) →
      1 ≤ B → ‖(2 : K)⁻¹‖ ≤ B →
      (∀ u, u ≠ 0 → ‖x u‖ ≤ B ∧ ‖y u‖ ≤ B ∧ ‖b u‖ ≤ B) →
      ∃ D : CurveBoxShort K V, D.x = x ∧ D.y = y ∧ D.b = b ∧ D.m = m ∧
        hParameter D.X₀ D.Y₀ = d.t ∧ D.X₀*d.w = X^2*d.t ∧ D.Y₀*d.w = X^3 ∧
        D.B = max B₀ B := by
  obtain ⟨X₀,Y₀,B₀,hB₀,hx,hy,hX,hY,ht,hcx,hcy⟩ := hChart_normalized p d
  refine ⟨B₀,hB₀,?_⟩
  intro V inst x y b m B eqn chord hB hinv bound
  have hpow (n : ℕ) : B₀^n ≤ (max B₀ B)^n :=
    pow_le_pow_left₀ (zero_le_one.trans hB₀) (le_max_left _ _) n
  refine ⟨⟨x,y,b,m,g₂,g₃,X₀,Y₀,eqn,chord,hx,hy,
    hChart_curve d hX hY h₂ h₄ h₆,hChart_derivative d hX hY,
    max B₀ B,hB.trans (le_max_right _ _),hinv.trans (le_max_right _ _),
    fun n => (hcx n).trans (hpow n),fun n => (hcy n).trans (hpow n),?_⟩,
    rfl,rfl,rfl,rfl,ht,hX,hY,rfl⟩
  intro u hu
  obtain ⟨hu₁,hu₂,hu₃⟩ := bound u hu
  exact ⟨hu₁.trans (le_max_right _ _),hu₂.trans (le_max_right _ _),hu₃.trans (le_max_right _ _)⟩

include p h₂ h₄ h₆ in
theorem curveBoxShortChart {V : Type} [AddCommGroup V] [Fintype V]
    (x y b : V → K) (m : V → V → K)
    (eqn : ∀ u, u ≠ 0 → y u ^ 2 = 4*x u ^ 3 - g₂*x u - g₃)
    (chord : ∀ u v, u ≠ 0 → v ≠ 0 → u ≠ v → u ≠ -v →
      x u ≠ x v ∧ y v - y u = 2*m u v*(x v - x u) ∧
      x (u+v) = m u v ^ 2 - x u - x v ∧ y (u+v) = -y u - 2*m u v*(x (u+v)-x u) ∧
      b (u+v) = b u + b v - m u v) :
    ∃ D : CurveBoxShort K V, D.x = x ∧ D.y = y ∧ D.b = b ∧ D.m = m ∧
      hParameter D.X₀ D.Y₀ = d.t ∧ D.X₀*d.w = X^2*d.t ∧ D.Y₀*d.w = X^3 := by
  classical
  obtain ⟨_,_,build⟩ := curveBoxShortChartUniform p d g₂ g₃ h₂ h₄ h₆
  let B := max (max 1 ‖(2 : K)⁻¹‖) (max ‖x‖ (max ‖y‖ ‖b‖))
  have bound : ∀ u, u ≠ 0 → ‖x u‖ ≤ B ∧ ‖y u‖ ≤ B ∧ ‖b u‖ ≤ B := by
    intro u _
    exact ⟨(norm_le_pi_norm x u).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (norm_le_pi_norm y u).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
      (norm_le_pi_norm b u).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
  obtain ⟨D,hx,hy,hb,hm,ht,hX,hY,_⟩ := build x y b m B eqn chord
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) bound
  exact ⟨D,hx,hy,hb,hm,ht,hX,hY⟩

end Q484.JointCrystal
