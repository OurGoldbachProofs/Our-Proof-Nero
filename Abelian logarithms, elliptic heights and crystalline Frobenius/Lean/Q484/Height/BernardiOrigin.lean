import Mathlib

namespace Q484.Height
namespace BernardiOrigin

variable {R S : Type*} [CommRing R] [CommRing S]

/-- In the projective chart [t:-1:s] use w=s/t and X=t²x.
The equation is w = t(a₁w+a₃w²)+t²D(w). -/
def D (a₂ a₄ a₆ w : R) := 1 + a₂*w + a₄*w^2 + a₆*w^3

def H (a₁ a₂ a₃ a₄ a₆ t w v : R) :=
  1 - t*(a₁ + a₃*(w+v)) - t^2*(a₂ + a₄*(w+v) + a₆*(w^2+w*v+v^2))

theorem chart (a₁ a₂ a₃ a₄ a₆ t s w : R) (ht : IsRegular t) (hs : s = t*w)
    (eq : s - a₁*t*s - a₃*s^2 = t^3 + a₂*t^2*s + a₄*t*s^2 + a₆*s^3) :
    w = t*(a₁*w+a₃*w^2) + t^2*D a₂ a₄ a₆ w := by
  subst s
  apply ht.left
  unfold D
  linear_combination eq

/-- The inversion [u:-1:s] ↦ [u:1-a₁u-a₃s:s] gives this
second-root relation without dividing by 2. -/
theorem inverse_root (a₁ a₂ a₃ a₄ a₆ u v r : R)
    (eq : v = u*(a₁*v+a₃*v^2) + u^2*D a₂ a₄ a₆ v)
    (neg : r*(1-u*(a₁+a₃*v)) = -u)
    (unit : IsUnit (1-u*(a₁+a₃*v))) :
    D a₂ a₄ a₆ v * (u+r) = -(a₁*v+a₃*v^2) := by
  apply unit.mul_right_cancel
  linear_combination (a₁+a₃*v)*eq + D a₂ a₄ a₆ v*neg

theorem difference (a₁ a₂ a₃ a₄ a₆ t u w v r X Y : R)
    (et : w = t*(a₁*w+a₃*w^2) + t^2*D a₂ a₄ a₆ w)
    (eu : v = u*(a₁*v+a₃*v^2) + u^2*D a₂ a₄ a₆ v)
    (root : D a₂ a₄ a₆ v * (u+r) = -(a₁*v+a₃*v^2))
    (xt : w*X = t^2) (yu : v*Y = u^2) :
    (u^2*X - t^2*Y)*H a₁ a₂ a₃ a₄ a₆ t w v =
      (t-u)*(t-r)*(-X*Y*D a₂ a₄ a₆ v) := by
  have h : (w-v)*H a₁ a₂ a₃ a₄ a₆ t w v =
      (t-u)*(t-r)*D a₂ a₄ a₆ v := by
    unfold H D at *
    linear_combination et - eu + (t-u)*root
  rw [← xt, ← yu]
  linear_combination -X*Y*h

/-- A local ring with residue map, or a formal series ring with
augmentation. The two chart normalizations imply X(0)=Y(0)=1. -/
theorem factor (a₁ a₂ a₃ a₄ a₆ t u w v r X Y : R)
    (et : w = t*(a₁*w+a₃*w^2) + t^2*D a₂ a₄ a₆ w)
    (eu : v = u*(a₁*v+a₃*v^2) + u^2*D a₂ a₄ a₆ v)
    (neg : r*(1-u*(a₁+a₃*v)) = -u)
    (xt : w*X = t^2) (yu : v*Y = u^2)
    (hw : IsRegular w) (hv : IsRegular v)
    (π : R →+* S) (locality : ∀ z, π z = 1 → IsUnit z)
    (ht : π t = 0) (hu : π u = 0) :
    ∃ U : R, IsUnit U ∧ π U = -1 ∧ u^2*X - t^2*Y = (t-u)*(t-r)*U := by
  have hneg : IsUnit (1-u*(a₁+a₃*v)) := locality _ (by simp [hu])
  have hd := difference a₁ a₂ a₃ a₄ a₆ t u w v r X Y et eu
    (inverse_root a₁ a₂ a₃ a₄ a₆ u v r eu neg hneg) xt yu
  have hh : π (H a₁ a₂ a₃ a₄ a₆ t w v) = 1 := by simp [H, ht]
  obtain ⟨d, hd'⟩ := (locality _ hh).exists_right_inv
  have hπd : π d = 1 := by simpa [hh] using congrArg π hd'
  have hπw : π w = 0 := by simpa [ht] using congrArg π et
  have hπv : π v = 0 := by simpa [hu] using congrArg π eu
  have hx : 1 = t*(a₁+a₃*w) + X*D a₂ a₄ a₆ w := by
    apply hw.left
    linear_combination et - D a₂ a₄ a₆ w*xt
  have hy : 1 = u*(a₁+a₃*v) + Y*D a₂ a₄ a₆ v := by
    apply hv.left
    linear_combination eu - D a₂ a₄ a₆ v*yu
  have hπX : π X = 1 := by simpa [ht, D, hπw] using congrArg π hx.symm
  have hπY : π Y = 1 := by simpa [hu, D, hπv] using congrArg π hy.symm
  refine ⟨-(X*Y*D a₂ a₄ a₆ v*d), (locality _ ?_).neg, ?_, ?_⟩
  · simp [hπX, hπY, D, hπv, hπd]
  · simp [hπX, hπY, D, hπv, hπd]
  · linear_combination d*hd - (u^2*X - t^2*Y)*hd'

theorem x_denominator {K : Type*} [Field K] (j : R →+* K)
    (t u r X Y U : R) (x y : K)
    (hx : j X = j t ^ 2 * x) (hy : j Y = j u ^ 2 * y)
    (h : u^2*X - t^2*Y = (t-u)*(t-r)*U) :
    j t ^ 2 * j u ^ 2 * (x-y) = (j t-j u)*(j t-j r)*j U := by
  have he := congrArg j h
  simp only [map_sub, map_mul, map_pow, hx, hy] at he
  linear_combination he

end BernardiOrigin
end Q484.Height

