import Q484.Signed.SigmaPointDisc
import Q484.Curve.DerivationAlgebraic
import Q484.Crystal.PartialHom
import Q484.Crystal.TraceNoTwoTorsion
import Q484.Crystal.Chord
import Q484.Crystal.InfPoints

namespace Q484.Signed
open Q484.Crystal WeierstrassCurve.Affine Filter

variable {K : Type} [Field K] [CharZero K] {F : Subfield K}
  (D : Derivation F K K) (W : WeierstrassCurve.Affine K)
  (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
  (da : D W.a₂ = 0) (db : D W.a₄ = 0) (dc : D W.a₆ = 0)

set_option maxHeartbeats 1800000 in
private theorem sigma_velocity_sum (A B C x y u v r s a b : K) (dA : D A = 0)
    (nx : x ≠ u) (dx : D x = 2*y*a) (dy : D y = (3*x^2 + 2*A*x + B)*a)
    (du : D u = 2*v*b) (dv : D v = (3*u^2 + 2*A*u + B)*b)
    (h : y^2 = x^3 + A*x^2 + B*x + C) (p : v^2 = u^3 + A*u^2 + B*u + C)
    (e : (r+A+x+u)*(x-u)^2 = (y-v)^2) (f : (s+y)*(x-u) = (y-v)*(x-r)) :
    D r = 2*s*(a+b) := by
  have aux : (3*x^2+2*A*x+B)*(x-u)-2*y*(y-v) = (x-r)*(x-u)^2 := by
    linear_combination e - h + p
  have aux' : (3*u^2+2*A*u+B)*(u-x)-2*v*(v-y) = (u-r)*(x-u)^2 := by
    linear_combination e - p + h
  have t := congrArg D e
  simp only [pow_two,Derivation.leibniz,smul_eq_mul,map_add,map_sub,dx,dy,dA,du,dv] at t
  apply mul_right_cancel₀ (pow_ne_zero 3 (sub_ne_zero.mpr nx))
  linear_combination (x-u)*t - 4*(y*a-v*b)*e +
    2*(y-v)*(a*aux+b*aux') - 2*(x-u)^2*(a+b)*f

include h1 h3 in
private theorem sigma_velocity_curve {x y : K} (h : W.Nonsingular x y) :
    y^2 = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ := by
  simpa only [h1,h3,zero_mul,add_zero] using (equation_iff ..).mp h.1

include h1 h3 da db dc in
private theorem sigma_velocity_eq {x y : K} (h : W.Nonsingular x y) :
    2*y*D y = (3*x^2+2*W.a₂*x+W.a₄)*D x := by
  have t := congrArg D (sigma_velocity_curve W h1 h3 h)
  simp only [pow_succ x 2,pow_two,Derivation.leibniz,smul_eq_mul,map_add,da,db,dc] at t
  linear_combination t

include h1 h3 da db dc in
private theorem sigma_velocity_pair {x y : K} (h : W.Nonsingular x y) (ny : y ≠ 0) :
    D x = 2*y*(D x/(2*y)) ∧ D y = (3*x^2+2*W.a₂*x+W.a₄)*(D x/(2*y)) := by
  have n := mul_ne_zero (two_ne_zero : (2 : K) ≠ 0) ny
  refine ⟨(mul_div_cancel₀ _ n).symm, ?_⟩
  rw [← mul_div_assoc, eq_div_iff n, mul_comm (D y)]
  exact sigma_velocity_eq D W h1 h3 da db dc h

variable [DecidableEq K] [IsAlgClosed K] [W.IsElliptic]

include h1 h3 da db dc in
set_option maxHeartbeats 1800000 in
private theorem sigma_velocity_hom :
    ∃ L : W.Point →+ K, ∀ x y (h : W.Nonsingular x y), D x = 2*y*L (.some x y h) := by
  letI : Infinite W.Point := infinite_affine_points W
  let U := {P : W.Point | affineCoords W P true ≠ 0}
  let c := fun P : W.Point => D (affineCoords W P false) / (2*affineCoords W P true)
  have good (a : K) : ∀ᶠ P in (cofinite : Filter W.Point), P ∈ U ∧ affineCoords W P false ≠ a := by
    filter_upwards [trace_no_two_torsion W a] with P hp
    refine ⟨?_,hp.2.1⟩
    intro hz
    exact hp.2.2 (by rw [h1,h3,hz]; ring)
  have hu : ∀ᶠ P in cofinite, P ∈ U := (good 0).mono fun _ h => h.1
  have add : ∀ P ∈ U, ∀ᶠ Q in cofinite, c (P+Q) = c P + c Q := by
    intro P hp
    have inj : Function.Injective (fun Q => P+Q) := fun _ _ h => add_left_cancel h
    filter_upwards [good (affineCoords W P false),inj.tendsto_cofinite.eventually hu] with Q hq hr
    cases P with
    | zero => exact (hp rfl).elim
    | some x y hx =>
      cases Q with
      | zero => exact (hq.1 rfl).elim
      | some u v hu' =>
        have nx : x ≠ u := Ne.symm hq.2
        obtain ⟨r,s,hs,eq,e,f⟩ := chord_sum_affine hx hu' nx
        change Point.some x y hx + Point.some u v hu' ∈ U at hr
        rw [eq] at hr ⊢
        have ns : s ≠ 0 := hr
        obtain ⟨dx,dy⟩ := sigma_velocity_pair D W h1 h3 da db dc hx hp
        obtain ⟨du,dv⟩ := sigma_velocity_pair D W h1 h3 da db dc hu' hq.1
        simp only [h1,h3,zero_mul,add_zero] at e f
        change D r / (2*s) = D x / (2*y) + D u / (2*v)
        rw [div_eq_iff (mul_ne_zero two_ne_zero ns),mul_comm _ (2*s)]
        exact sigma_velocity_sum D _ _ _ _ _ _ _ _ _ _ _ da nx dx dy du dv
          (sigma_velocity_curve W h1 h3 hx) (sigma_velocity_curve W h1 h3 hu') e f
  obtain ⟨L,hL,_⟩ := partial_hom_cofinite U hu c add
  refine ⟨L,?_⟩
  intro x y h
  by_cases ny : y = 0
  · have nz : 3*x^2+2*W.a₂*x+W.a₄ ≠ 0 := by
      have hn := ((nonsingular_iff' ..).mp h).2
      simp [h1,h3,ny] at hn
      intro e
      apply hn
      linear_combination -e
    have eq := sigma_velocity_eq D W h1 h3 da db dc h
    subst y
    rw [mul_zero,zero_mul] at eq ⊢
    exact (mul_eq_zero.mp eq.symm).resolve_left nz
  · rw [hL (.some x y h) ny]
    exact (sigma_velocity_pair D W h1 h3 da db dc h ny).1

theorem sigma_kernel_descent_of_coeffs (V : WeierstrassCurve.Affine K) [V.IsElliptic]
    (F : Subfield K) [IsAlgClosed F] {G : Type*} [AddCommGroup G]
    (φ : V.Point →+ G) [Finite φ.ker]
    (h1 : V.a₁ = 0) (h3 : V.a₃ = 0) (ha : V.a₂ ∈ F) (hb : V.a₄ ∈ F) (hc : V.a₆ ∈ F) :
    ∀ T : φ.ker, T ≠ 0 → sigmaPointX (T : V.Point) ∈ F := by
  intro T _
  suffices ∀ D : Derivation F K K, D (sigmaPointX (T : V.Point)) = 0 by
    obtain ⟨a,ea⟩ := Q484.Curve.derivation_algebraic _ this
    rw [← ea]
    exact a.property
  intro D
  have const (a : K) (h : a ∈ F) : D a = 0 := D.map_algebraMap (⟨a,h⟩ : F)
  obtain ⟨L,hL⟩ := sigma_velocity_hom D V h1 h3 (const _ ha) (const _ hb) (const _ hc)
  have hz : L (φ.ker.subtype T) = 0 := by
    have he := congrArg (L.comp φ.ker.subtype) (show Nat.card φ.ker • T = 0 from card_nsmul_eq_zero')
    rw [map_nsmul,map_zero,nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  change L (T : V.Point) = 0 at hz
  generalize (T : V.Point) = P at hz ⊢
  cases P with
  | zero => exact map_zero D
  | some x y h => change D x = 0; rw [hL x y h,hz,mul_zero]

theorem sigma_kernel_descent (E : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K]
    [IsAlgClosed K] [DecidableEq K] [(E.map (algebraMap ℚ K)).IsElliptic]
    (F : Subfield K) [IsAlgClosed F] {G : Type*} [AddCommGroup G]
    (φ : (E.map (algebraMap ℚ K)).toAffine.Point →+ G) [Finite φ.ker]
    (h1 : (E.map (algebraMap ℚ K)).a₁ = 0) (h3 : (E.map (algebraMap ℚ K)).a₃ = 0) :
    ∀ T : φ.ker, T ≠ 0 → sigmaPointX (T : (E.map (algebraMap ℚ K)).toAffine.Point) ∈ F := by
  have mem (a : ℚ) : algebraMap ℚ K a ∈ F := by
    exact SubfieldClass.ratCast_mem F a
  exact sigma_kernel_descent_of_coeffs _ F φ h1 h3 (mem E.a₂) (mem E.a₄) (mem E.a₆)

end Q484.Signed

