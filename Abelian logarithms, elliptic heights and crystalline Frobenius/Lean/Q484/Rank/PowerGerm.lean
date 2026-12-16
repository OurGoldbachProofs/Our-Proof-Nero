import Q484.Rank.PowerParameter
import Q484.Spread.ChartStalk

namespace Q484.Rank
open Q484.Geometry Q484.Spread CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

theorem productRegularChart_germ {K : Type} [Field K] [CharZero K]
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {I ρ : Type} [Finite I] [Fintype ρ] (D : A.parameters ρ)
    (f : I → (B.variety.left ⟶ A.variety.left))
    (he : ∀ i, f i (pointSupport B.variety B.origin) ∈ D.U)
    {g : ℕ} (sel : I × ρ ≃ Fin g) (i : I) (j : ρ)
    (h₀ : B.origin.left ≫ f i = fieldSpecMap ℚ K ≫ A.origin.left) :
    (productRegularChart A B D f he sel).germ (sel (i,j)) =
      localPull (X := A.variety) (Y := B.variety) (e := A.origin) (d := B.origin)
        (f i) h₀ (D.germ j) := by
  rw [localPull_germ D (f i) h₀]
  unfold RegularChart.germ productRegularChart
  simp only [Equiv.symm_apply_apply]
  exact B.variety.left.presheaf.germ_res_apply
    (homOfLE (productRegularOpen_le A B D f i)) (pointSupport B.variety B.origin)
    (Set.mem_iInter.mpr he) ((f i).app D.U (D.coord j))

theorem powerParameters_germ (A P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    (B : AbelianVariety K) {I : Type} [Finite I]
    (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
    (e : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (he : e.hom ≫ pullback.snd _ _ = B.variety.hom)
    (ha : ∀ x y : B.points, powerBaseEquiv P K B e he (x+y) =
      powerBaseEquiv P K B e he x + powerBaseEquiv P K B e he y)
    {ρ : Type} [Fintype ρ] (D : A.parameters ρ) {g : ℕ} (sel : I × ρ ≃ Fin g)
    (i : I) (j : ρ) :
    (powerParameters A P K B π h e he ha D sel).germ (sel (i,j)) =
      localPull (X := A.variety) (Y := B.variety) (e := A.origin) (d := B.origin)
        (powerCoordinateMap A P K B π e i) (powerCoordinateMap_zero A P K B π h e he ha i)
        (D.germ j) :=
  productRegularChart_germ A B D _ (power_origin_mem A P K B π h e he ha D)
    sel i j (powerCoordinateMap_zero A P K B π h e he ha i)

end Q484.Rank
