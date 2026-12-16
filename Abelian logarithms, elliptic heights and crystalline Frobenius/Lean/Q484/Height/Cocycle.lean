import Mathlib

namespace Q484.Height

variable {G K : Type*} [AddCommGroup G] [Field K]

/- §6, hp-cocycle. All identities concern points in the indicated
meromorphic charts. The fixed marking q is absorbed in H. -/
def poincareCocycle (H : G → K) (u v : G) : K :=
  H (u + v) / (H u * H v)

theorem poincare_assoc (H : G → K) (u v w : G)
    (hu : H u ≠ 0) (hv : H v ≠ 0) (hw : H w ≠ 0)
    (huv : H (u + v) ≠ 0) (hvw : H (v + w) ≠ 0) :
    poincareCocycle H u v * poincareCocycle H (u + v) w =
      poincareCocycle H v w * poincareCocycle H u (v + w) := by
  unfold poincareCocycle
  rw [add_assoc u v w]
  field_simp
  <;> ring

theorem poincare_mul (H : G → K) (u v : G)
    (hu : H u ≠ 0) (hv : H v ≠ 0)
    (exp : K → K) (exp_add : ∀ a b, exp (a + b) = exp a * exp b)
    (a b : K) :
    (exp a * H u) * (exp b * H v) * poincareCocycle H u v =
      exp (a + b) * H (u + v) := by
  rw [exp_add]
  unfold poincareCocycle
  field_simp
  <;> ring

def poincareFrame (σ : G → K) (q : G) (s : K) (e : G → K) (z : G) : K :=
  s * σ (z + q) / (σ z * σ q) * e z

/- The exponential factor here is exp(-tq). The sigma addition identity
in cross-multiplied form remains an analytic obligation (hp-cocycle,
the paragraph on residues). No analytic continuation is used below. -/
theorem poincare_reciprocal (σ ζ e : G → K) (z v q : G) (s : K)
    (hs : s ≠ 0) (hz : σ z ≠ 0) (hv : σ v ≠ 0) (hq : σ q ≠ 0)
    (hzq : σ (z + q) ≠ 0) (hvq : σ (v + q) ≠ 0)
    (hzv : σ (z + v) ≠ 0) (hzvq : σ (z + v + q) ≠ 0)
    (ez : e z ≠ 0) (ev : e v ≠ 0) (he : e (z + v) = e z * e v)
    (hσ : σ (z + q) * σ (v + q) * σ (z + v) =
      (ζ z + ζ v + ζ q - ζ (z + v + q)) * σ z * σ v * σ q * σ (z + v + q)) :
    1 / (s * poincareCocycle (poincareFrame σ q s e) z v) =
      ζ z + ζ v + ζ q - ζ (z + v + q) := by
  unfold poincareCocycle poincareFrame
  rw [he]
  field_simp
  <;> linear_combination hσ

/- Weierstrass zeta addition on two ordinary affine charts. -/
theorem poincare_two_slopes (ζ X Y : G → K) (z v q : G)
    (h₁ : ζ (z + v) = ζ z + ζ v + (Y z - Y v) / (2 * (X z - X v)))
    (h₂ : ζ (z + v + q) = ζ (z + v) + ζ q +
      (Y (z + v) - Y q) / (2 * (X (z + v) - X q))) :
    ζ z + ζ v + ζ q - ζ (z + v + q) =
      -((Y z - Y v) / (2 * (X z - X v))) -
      (Y (z + v) - Y q) / (2 * (X (z + v) - X q)) := by
  rw [h₂, h₁]
  ring

theorem poincare_b_add (ζ X Y : G → K) (z v : G) (t t' : K)
    (h : ζ (z + v) = ζ z + ζ v + (Y z - Y v) / (2 * (X z - X v))) :
    t + t' - ζ (z + v) =
      (t - ζ z) + (t' - ζ v) - (Y z - Y v) / (2 * (X z - X v)) := by
  rw [h]
  ring

/- Evaluate the form alpha on an arbitrary tangent vector after
logarithmic differentiation of sigma and exp. -/
theorem poincare_alpha (ζ X Y : K → K) (z q dz dt dγ : K)
    (h : ζ (z + q) = ζ z + ζ q + (Y z - Y q) / (2 * (X z - X q))) :
    dγ + (ζ (z + q) - ζ z) * dz - q * dt -
      (Y z - Y q) / (2 * (X z - X q)) * dz =
      dγ + ζ q * dz - q * dt := by
  rw [h]
  ring

end Q484.Height
