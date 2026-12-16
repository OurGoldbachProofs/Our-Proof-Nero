import Q484.Projection.GGKPoint
import Q484.Projection.GGKPolynomial
import Q484.Projection.GGKUniform

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.AddChange
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [Fintype J]
  {A : AbelianVariety K}


theorem ggk_piece {W V : A.variety.left.Opens} (hW : IsAffineOpen W)
    (r : Γ(A.variety.left, W)) (hr : A.variety.left.basicOpen r ≤ V)
    (z : I → Γ(A.variety.left, W)) (hz : Function.Surjective (MvPolynomial.aeval (R := K) z))
    (s : J → Γ(A.variety.left, V)) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (y : A.pointsOver F)
        (hw : y.toMul.left (⊥ : PrimeSpectrum F) ∈ W)
        (hv : y.toMul.left (⊥ : PrimeSpectrum F) ∈ V),
        y.toMul.left (⊥ : PrimeSpectrum F) ∈ A.variety.left.basicOpen r →
        affineHeight (fun j => ambientEval V y.toMul hv (s j)) ≤
          D * max 0 (affineHeight (fun i => ambientEval W y.toMul hw (z i))) + B := by
  obtain ⟨b, hb⟩ := ggk_point (A := A) hW r hr s
  choose P hP using fun j => hz (b j)
  obtain ⟨B,D,hB,hD,hval⟩ := ggk_polynomial P
  refine ⟨B,D,hB,hD,?_⟩
  intro F _ _ _ y hw hv hy
  obtain ⟨hne, he⟩ := hb F y hw hv hy
  let x := fun i => ambientEval W y.toMul hw (z i)
  have hq (j : Option J) : ambientEval W y.toMul hw (b j) = MvPolynomial.aeval x (P j) := by
    rw [← hP j]
    exact MvPolynomial.comp_aeval_apply z (ambientEval W y.toMul hw) (P j)
  rw [hq] at hne
  have hs : (fun j => ambientEval V y.toMul hv (s j)) =
      (fun j => MvPolynomial.aeval x (P (some j)) / MvPolynomial.aeval x (P none)) := by
    funext j
    rw [he j, hq, hq]
  rw [hs]
  exact (hval F x hne).trans
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hD) le_rfl)

end Q484.AddChange
