import Q484.Rank.PowerGerm
import Q484.Rank.ProductDerivative

namespace Q484.Rank
open Q484.Geometry Q484.Spread CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

variable (A P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    (B : AbelianVariety K) {I : Type} [Fintype I]
    (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
    (e : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (he : e.hom ≫ pullback.snd _ _ = B.variety.hom)
    (ha : ∀ x y : B.points, powerBaseEquiv P K B e he (x+y) =
      powerBaseEquiv P K B e he x + powerBaseEquiv P K B e he y)
    {ρ : Type} [Fintype ρ] (D : A.parameters ρ) {g : ℕ} (sel : I × ρ ≃ Fin g)

theorem powerParameters_good (hD : A.goodParameters D)
    (T : (I → K ⊗[ℚ] lieSpace A.variety A.origin) ≃ₗ[K] lieSpace B.variety B.origin)
    (hT : ∀ (v : I → lieSpace A.variety A.origin) (i : I) (a : Lie.localRing A.variety A.origin),
      Lie.eval B.variety B.origin (T (fun j => 1 ⊗ₜ[ℚ] v j))
        (localPull (X := A.variety) (Y := B.variety) (e := A.origin) (d := B.origin)
          (powerCoordinateMap A P K B π e i) (powerCoordinateMap_zero A P K B π h e he ha i) a) =
        algebraMap ℚ K (Lie.eval A.variety A.origin (v i) a)) :
    B.goodParameters (powerParameters A P K B π h e he ha D sel) := by
  letI := lieSpace_finite A.variety A.origin
  letI := lieSpace_finite B.variety B.origin
  constructor
  · intro k
    obtain ⟨⟨i,j⟩,rfl⟩ := sel.surjective k
    let f := powerCoordinateMap A P K B π e
    let ho := power_origin_mem A P K B π h e he ha D
    have hv := productRegularChart_evalK A B D f ho sel 0 ho i j
    have hx := powerCoordinateMap_zero A P K B π h e he ha i
    have heq : sectionValue D.U (D.coord j) ((0 : B.points).toMul.left ≫ f i) (ho i) =
        D.eval (A.extend K 0).toMul (chart_extend_mem A K D 0 D.he) j := by
      exact power_section_equal K (D.coord j) _ _ (ho i) (chart_extend_mem A K D 0 D.he) hx
    exact hv.trans (heq.trans ((chart_extend_eval A K D 0 D.he j).trans
      ((congrArg (algebraMap ℚ K) (hD.1 j)).trans (map_zero _))))
  · refine product_derivative_bijective (LinearEquiv.ofBijective (chartDerivative D) hD.2)
      (chartDerivative (powerParameters A P K B π h e he ha D sel)) sel T ?_
    intro v i j
    change Lie.eval B.variety B.origin (T (fun k => 1 ⊗ₜ[ℚ] v k))
        ((powerParameters A P K B π h e he ha D sel).germ (sel (i,j))) =
      algebraMap ℚ K (Lie.eval A.variety A.origin (v i) (D.germ j))
    rw [powerParameters_germ]
    exact hT v i (D.germ j)

end Q484.Rank

