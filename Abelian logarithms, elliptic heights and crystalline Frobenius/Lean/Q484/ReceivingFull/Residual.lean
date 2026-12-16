import Q484.Local.BaseCorrection
import Q484.Tensor.LocalPath

namespace Q484.ReceivingFull
open Q484.Local Q484.Tensor MvPolynomial

variable {K L I T : Type*} [Field K] [NormedField L] [Fintype I] [DecidableEq I]

/-- Section 3.4, one receiving place and one shift. In the node exclusion
argument A is the product of the true shift matrix with the fixed correction.
The variables are evaluated in L after the entire polynomial is mapped. -/
theorem residual_pair (ρ : K →+* L)
    (ultra : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (A : Matrix I I K) (O : Matrix I I L) (D : Matrix I I (MvPolynomial T K))
    (U lift : Matrix I I K) (x : T → L) (M P : ℝ)
    (hsize : (2 : ℝ)^(-40 * (2 * P)) ≤ (2 : ℝ)^M)
    (htrue : ∀ i j, ‖ρ (A i j)‖ ≤ (2 : ℝ)^M)
    (htaylor : ∀ i j, ‖(O - (D.map (MvPolynomial.map ρ)).map (eval x)) i j‖ ≤
      (2 : ℝ)^(-40 * (2 * P)))
    (hlift : ∀ i j, ‖(A.map ρ - O + (D.map (MvPolynomial.map ρ)).map (eval x) *
      (1 - U.map ρ) - lift.map ρ) i j‖ ≤ (2 : ℝ)^(-40 * (2 * P))) (i j : I) :
    localPair ((2 : ℝ)^M) ((2 : ℝ)^(-40 * (2 * P))) (ρ (A i j))
      (eval x (MvPolynomial.map ρ ((D * U.map C + lift.map C : Matrix I I (MvPolynomial T K)) i j))) := by
  letI : Algebra K L := ρ.toAlgebra
  have h := local_shift_residual ultra (A.map ρ) O (U.map ρ)
    (D.map (MvPolynomial.map ρ)) x lift (2 * P) ((2 : ℝ)^M) hsize htrue htaylor hlift
  have hm : (D * U.map C + lift.map C).map (MvPolynomial.map ρ) =
      D.map (MvPolynomial.map ρ) * (U.map ρ).map C + (lift.map ρ).map C :=
    base_correction_map (F := L) D U lift
  have he : MvPolynomial.map ρ ((D * U.map C + lift.map C : Matrix I I (MvPolynomial T K)) i j) =
      (D.map (MvPolynomial.map ρ) * (U.map ρ).map C + (lift.map ρ).map C : Matrix I I (MvPolynomial T L)) i j :=
    congrArg (fun W : Matrix I I (MvPolynomial T L) => W i j) hm
  rw [he]
  exact ⟨htrue i j, h.2 i j, h.1 i j⟩

end Q484.ReceivingFull

