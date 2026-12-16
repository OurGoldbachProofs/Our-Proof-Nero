import Q484.Crystal.TraceSlopeVector
import Q484.Crystal.TraceZetaConnected

namespace Q484.Crystal
open IsLocalRing
set_option maxHeartbeats 2400000

theorem trace_slope_complex {R K : Type*} [CommRing R] [IsLocalRing R]
    [NormedField K] [CharZero K] 
    [DecidableEq (ResidueField (PowerSeries R))]
    (i : R →+* K) (hi : ∀ r, ‖i r‖ ≤ 1) (j : PowerSeries K →+* ℂ)
    (W : WeierstrassCurve.Affine (ResidueField (PowerSeries R))) [W.IsElliptic]
    (N : ℕ) (positive : 0 < N) (unit : IsUnit (N : PowerSeries R))
    (card : Nat.card {P : W.Point // N • P = 0} = N^2)
    (x y : W.Point → PowerSeries R)
    (red : ∀ P, N • P = 0 → P ≠ 0 → residue _ (x P) = affineCoords W P false)
    (E : WeierstrassCurve.Affine ℂ) (a₁ a₃ b₂ : PowerSeries R)
    (e₁ : E.a₁ = j (a₁.map i)) (e₃ : E.a₃ = j (a₃.map i)) (e₂ : E.b₂ = j (b₂.map i))
    (U₀ V₀ ζ : ℂ → ℂ) (z t : W.Point → ℂ)
    (hx : ∀ P, N • P = 0 → P ≠ 0 → U₀ (z P) = j ((x P).map i) + E.b₂/12)
    (hy : ∀ P, N • P = 0 → P ≠ 0 →
      V₀ (z P) = 2*j ((y P).map i) + E.a₁*j ((x P).map i) + E.a₃)
    (Λ : AddSubgroup ℂ) (η : Λ →+ ℂ)
    (period : ∀ P Q, N • P = 0 → N • Q = 0 →
      ∃ w : Λ, z P + z Q = z (P+Q) + w.val ∧ t P + t Q = t (P+Q) + η w)
    (quasi : ∀ P, N • P = 0 → P ≠ 0 → ∀ w : Λ, ζ (z P + w.val) = ζ (z P) + η w)
    (A B : ℂ) (S : Set ℂ) (mem : ∀ P, N • P = 0 → P ≠ 0 → z P ∈ S)
    (curve : ∀ u ∈ S, (V₀ u)^2 = 4*(U₀ u)^3-A*U₀ u-B)
    (dx : ∀ u ∈ S, HasDerivAt U₀ (V₀ u) u)
    (dy : ∀ u ∈ S, HasDerivAt V₀ (6*(U₀ u)^2-A/2) u)
    (dz : ∀ u ∈ S, HasDerivAt ζ (-U₀ u) u)
    (add : ∀ u ∈ S, ∀ w ∈ S, U₀ u ≠ U₀ w → u+w ∈ S ∧
      U₀ (u+w) = ((V₀ u-V₀ w)/(2*(U₀ u-U₀ w)))^2 - U₀ u - U₀ w)
    (openS : IsOpen S) (countable : (Sᶜ : Set ℂ).Countable)
    (stable : ∀ u ∈ S, -u ∈ S)
    (ex : ∀ u ∈ S, U₀ (-u) = U₀ u) (ey : ∀ u ∈ S, V₀ (-u) = -V₀ u)
    (ez : ∀ u ∈ S, ζ (-u) = -ζ u)
    (periodX : ∀ u ∈ S, ∀ w : Λ, U₀ (u+w.val) = U₀ u)
    (T : W.Point) (hT : N • T = 0) (nz : T ≠ 0)
    : ∃ U v V : PowerSeries K, j U = V₀ (z T) ∧ j v = t T - ζ (z T) ∧ j V = U₀ (z T) ∧
      ∀ n : ℕ, ‖U.coeff n‖ ≤ 1 ∧ ‖v.coeff n‖ ≤ ‖(2 : K)⁻¹‖ ∧
        ‖V.coeff n‖ ≤ ‖(12 : K)⁻¹‖ := by
  refine trace_slope_vector i hi j W N positive unit card x y red E a₁ a₃ b₂ e₁ e₃ e₂
    U₀ V₀ ζ z t hx hy Λ η period quasi ?_ ?_ T hT nz
  · intro P hp np
    obtain ⟨w₀,h₀,_⟩ := period 0 0 (nsmul_zero _) (nsmul_zero _)
    rw [add_zero] at h₀
    have zero := add_left_cancel h₀
    obtain ⟨w,hw,_⟩ := period P (-P) hp (by
      have hn : N • (P + -P) = N • (0 : W.Point) :=
        congrArg (fun a : W.Point => N • a) (add_neg_cancel P)
      rw [nsmul_add,hp,zero_add,nsmul_zero] at hn
      exact hn)
    rw [add_neg_cancel,zero] at hw
    have h : z (-P) = -z P + (w₀+w).val := by
      change z (-P) = -z P + (w₀.val+w.val)
      rw [← hw,neg_add_cancel_left]
    rw [h,periodX _ (stable _ (mem P hp np)),ex _ (mem P hp np)]
  · intro P Q hp hq np nq sep
    exact trace_zeta_connected A B U₀ V₀ ζ S curve dx dy dz add
      (fun w _ => trace_zeta_domain U₀ S openS countable
        (fun u hu => (dx u hu).differentiableAt.differentiableWithinAt) w) stable ex ey ez
      _ _ (mem P hp np) (mem Q hq nq) sep

end Q484.Crystal




