import Q484.JointCrystal.CurveBoxRigidChart
import Q484.JointCrystal.CurveBoxSectionScalar
import Q484.JointCrystal.CurveBoxRegularLimit

namespace Q484.JointCrystal
open Filter Topology Q484.Crystal Q484.Signed MvPolynomial
set_option maxHeartbeats 3000000

theorem curveBoxSectionChart {K α : Type*} [NormedField K] [CharZero K] [DecidableEq K]
    {l : Filter α} [l.NeBot] (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (T : α → W.Point) (ht : ∀ᶠ t in l, T t ≠ 0)
    (hx : ∀ᶠ t in l, affineCoords W (T t) false ≠ 0)
    (hy : ∀ᶠ t in l, 2 * affineCoords W (T t) true ≠ 0)
    (hqx : Tendsto (fun t => (affineCoords W (T t) false)⁻¹) l (𝓝 0))
    (hry : Tendsto (fun t => (2 * affineCoords W (T t) true)⁻¹) l (𝓝 0))
    (N : ℕ) (P U Q : W.Point) (hP : N • P = 0) (hU : N • U = 0) (hQ : N • Q ≠ 0)
    (hp : P ≠ 0) (hu : U ≠ 0) (ne : P ≠ U) (neg : P ≠ -U)
    (c : W.Point → K) (q : K) (hq : q ≠ 0)
    (e : CurveBoxSectionIso U Q)
    (ev : curveBoxSectionAt U Q e P (c P))
    (evt : ∀ᶠ t in l, curveBoxSectionAt U Q e (T t) (c (T t)))
    (f g : MvPolynomial Bool K) (hg : eval 0 g ≠ 0) (hf : eval 0 f = eval 0 g)
    (reg : ∀ᶠ t in l,
      let s := -2 * affineCoords W (T t) false / (2 * affineCoords W (T t) true)
      let w := -2 * (2 * affineCoords W (T t) true)⁻¹
      q * c (T t) * eval (curveBoxOriginPair s w) g = s * eval (curveBoxOriginPair s w) f) :
    c P = (-q * (curveBoxSlope W P U + curveBoxSlope W (P+U) Q))⁻¹ := by
  obtain ⟨a,ha,ideal⟩ := curveBoxSectionScalar U Q e
  rw [mul_right_comm] at ideal
  refine curveBoxRigidChart W h₁ h₂ h₃ T ht hx hy hqx hry N P U Q hP hU hQ hp hu ne neg c q hq
    ?_ a ideal (ev.eval U Q e a ha P _) (evt.mono fun t h => h.eval U Q e a ha (T t) _)
  have hs := curveBoxSlopeParameter (fun t => affineCoords W (T t) false)
    (fun t => 2 * affineCoords W (T t) true) hx hy hqx (-4*W.a₄) (-4*W.a₆)
    (ht.mono fun t h => curveBoxShortEqn W h₁ h₂ h₃ (T t) h)
  have hw := hry.const_mul (-2 : K)
  rw [mul_zero] at hw
  obtain ⟨ng,lim⟩ := curveBoxRegularLimit hs hw f g hg
  rw [hf,div_self hg] at lim
  have he := lim.const_mul q⁻¹
  rw [mul_one] at he
  apply he.congr'
  filter_upwards [reg,hx,hy,ng] with t eq nx ny nz
  have sn := div_ne_zero (mul_ne_zero (by norm_num : (-2 : K) ≠ 0) nx) ny
  dsimp only at eq ⊢
  apply mul_left_cancel₀ hq
  rw [← mul_assoc,mul_inv_cancel₀ hq,one_mul,← mul_div_assoc,div_eq_div_iff nz sn,mul_comm]
  exact eq.symm

end Q484.JointCrystal


