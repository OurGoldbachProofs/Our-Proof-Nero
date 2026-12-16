import Q484.Rank.PowerCoordinateMap
import Q484.Rank.ProductRegularChart
import Q484.Rank.ChartExtension

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

variable (A P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    (B : AbelianVariety K) {I : Type} [Finite I]
    (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
    (e : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (he : e.hom ≫ pullback.snd _ _ = B.variety.hom)
    (ha : ∀ x y : B.points, powerBaseEquiv P K B e he (x+y) =
      powerBaseEquiv P K B e he x + powerBaseEquiv P K B e he y)
    {ρ : Type} [Fintype ρ] (D : A.parameters ρ) {g : ℕ} (sel : I × ρ ≃ Fin g)

include h ha in
theorem power_origin_mem (i : I) :
    powerCoordinateMap A P K B π e i (pointSupport B.variety B.origin) ∈ D.U := by
  change ((0 : B.points).toMul.left ≫ powerCoordinateMap A P K B π e i)
    (⊥ : PrimeSpectrum K) ∈ D.U
  rw [powerCoordinateMap_zero A P K B π h e he ha]
  exact chart_extend_mem A K D 0 D.he

def powerParameters := productRegularChart A B D (powerCoordinateMap A P K B π e)
  (power_origin_mem A P K B π h e he ha D) sel

theorem power_section_equal {X : Scheme} {U : X.Opens} (s : Γ(X, U))
    (x y : Spec (.of K) ⟶ X) (hx : x (⊥ : PrimeSpectrum K) ∈ U)
    (hy : y (⊥ : PrimeSpectrum K) ∈ U) (hxy : x = y) :
    sectionValue U s x hx = sectionValue U s y hy := by subst y; rfl

theorem power_parameter_match (p : ℕ) [Fact p.Prime]
    (E : Type) [NontriviallyNormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E] [Algebra K E]
    (v : I → A.points) (hv : ∀ i, pointSupport A.variety (v i).toMul ∈ D.U)
    (k : I × ρ) :
    B.parameterValues (L := E) (powerParameters A P K B π h e he ha D sel)
      ((powerCoordinates A P K B π h e he ha).symm (fun j => A.extend K (v j))) (sel k) =
      algebraMap ℚ_[p] E (A.parameterValues (L := ℚ_[p]) D (v k.1) k.2) := by
  let x := (powerCoordinates A P K B π h e he ha).symm (fun j => A.extend K (v j))
  let f := powerCoordinateMap A P K B π e
  have hx (i : I) : f i (pointSupport B.variety x.toMul) ∈ D.U := by
    change (x.toMul.left ≫ f i) (⊥ : PrimeSpectrum K) ∈ D.U
    have hc : x.toMul.left ≫ f i = (A.extend K (v i)).toMul.left :=
      powerCoordinateMap_symm A P K B π h e he ha v i
    rw [hc]
    exact chart_extend_mem A K D _ (hv i)
  let ho := power_origin_mem A P K B π h e he ha D
  have hmem := (productRegularChart_mem A B D f ho sel x).mpr hx
  obtain ⟨i,j⟩ := k
  unfold AbelianVariety.parameterValues
  erw [dite_eq_left hmem, dite_eq_left (hv i)]
  have hval := productRegularChart_evalK A B D f ho sel x hx i j
  have hsec := power_section_equal K (D.coord j) (x.toMul.left ≫ f i) (A.extend K (v i)).toMul.left
    (hx i) (chart_extend_mem A K D _ (hv i)) (powerCoordinateMap_symm A P K B π h e he ha v i)
  have hcoord := hval.trans (hsec.trans (chart_extend_eval A K D _ (hv i) j))
  have eq : (algebraMap K E).comp (algebraMap ℚ K) =
      (algebraMap ℚ_[p] E).comp (algebraMap ℚ ℚ_[p]) := Subsingleton.elim _ _
  exact (congrArg (algebraMap K E) hcoord).trans (DFunLike.congr_fun eq _)

end
end Q484.Rank


