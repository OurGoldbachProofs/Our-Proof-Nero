import Q484.Signed.CMMarkShearedCut
import Q484.Signed.CMMarkShearMonomial

namespace Q484.Signed
open Polynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem cm_sheared_polynomial_cut (P : ℕ → Polynomial K) (J L : ℕ)
    {A r : ℝ} {v : K} (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hd : ∀ h, (P h).natDegree ≤ 2*J)
    (hb : ∀ h j, j ≤ 2*J → ‖(P h).coeff j‖ ≤ A * r^h)
    (hs : HasSum (fun h => (P h).eval 1) v) :
    ‖v - cmShearedCut (fun h j => (P h).coeff j) J L‖ ≤ A * r^(L+1-2*J) := by
  refine cm_sheared_cut_error _ J L hA hr hr' hb ?_
  apply hs.congr_fun
  intro h
  exact cm_shear_coeff_sum (P h) (hd h)

theorem cm_sheared_polynomial_matrix {X : Type*} (P : X → X → ℕ → Polynomial K)
    (J L : ℕ) {A r : ℝ} {V : Matrix X X K} (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hd : ∀ i j h, (P i j h).natDegree ≤ 2*J)
    (hb : ∀ i j h k, k ≤ 2*J → ‖(P i j h).coeff k‖ ≤ A * r^h)
    (hs : ∀ i j, HasSum (fun h => (P i j h).eval 1) (V i j)) :
    let D := Matrix.of fun i j => cmShearedCut (fun h k => (P i j h).coeff k) J L
    ∀ i j, ‖V i j - D i j‖ ≤ A * r^(L+1-2*J) :=
  fun i j => cm_sheared_polynomial_cut (P i j) J L hA hr hr' (hd i j) (hb i j) (hs i j)

end Q484.Signed
