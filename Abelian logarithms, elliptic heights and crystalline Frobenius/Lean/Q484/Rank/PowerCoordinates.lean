import Q484.Rank.PowerBaseChange
import Q484.Rank.RationalPower
import Q484.Rank.BaseGalois
import Q484.Rank.PowerTopology

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj
noncomputable section

variable (A P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    (B : AbelianVariety K) {I : Type}
    (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
    (e : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (he : e.hom ≫ pullback.snd _ _ = B.variety.hom)
    (ha : ∀ x y : B.points, powerBaseEquiv P K B e he (x+y) =
      powerBaseEquiv P K B e he x + powerBaseEquiv P K B e he y)

include h ha in
def powerCoordinates : B.points ≃+ (I → A.pointsOver K) :=
  AddEquiv.trans (show B.points ≃+ P.pointsOver K from
    { toEquiv := powerBaseEquiv P K B e he, map_add' := ha }) (powerEquiv A P K π h)

include h ha in
theorem powerCoordinates_galois :
    letI := powerTopology B (powerCoordinates A P K B π h e he ha)
    ∀ σ : K ≃ₐ[ℚ] K, Continuous (fun x : I → A.pointsOver K => σ • x) := by
  letI := schemePointZariski B.variety
  letI := baseTopology P K
  let u := powerCoordinates A P K B π h e he ha
  letI := powerTopology B u
  let b := powerBaseHomeomorph P K B e he
  intro σ
  apply (powerInducing B u).continuous_iff.mpr
  apply b.isInducing.continuous_iff.mpr
  have heq (y : I → A.pointsOver K) : b (u.symm y) = (powerEquiv A P K π h).symm y :=
    (powerBaseEquiv P K B e he).apply_symm_apply _
  have eq : b ∘ (u.symm ∘ (fun x : I → A.pointsOver K => σ • x)) =
      (fun z : P.pointsOver K => σ • z) ∘ (b ∘ u.symm) := by
    funext y
    simp only [Function.comp_apply, heq, powerEquiv_symm_smul]
  rw [eq]
  exact (base_galois_continuous P K σ).comp
    (b.continuous.comp (powerInducing B u).continuous)

end
end Q484.Rank
