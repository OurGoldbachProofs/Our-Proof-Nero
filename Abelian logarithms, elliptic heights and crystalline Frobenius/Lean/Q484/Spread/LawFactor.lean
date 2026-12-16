import Q484.Spread.LawHom
import Q484.Spread.Intermediate

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open MonoidalCategory Functor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.Spread.Model

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {X U : Over (Spec (.of F))} {Y V : Over (Spec (.of K))}
  (M : Model X Y)

theorem proj_of_overIso_map (N : Model U V) (a : V ⟶ Y) (b : U ⟶ X)
    (h : N.overIso.hom ≫ (Over.pullback (fieldSpecMap F K)).map b = a ≫ M.overIso.hom) :
    a.left ≫ M.proj = N.proj ≫ b.left := by
  have hp : ((Over.pullback (fieldSpecMap F K)).map b).left ≫
      pullback.fst X.hom (fieldSpecMap F K) =
      pullback.fst U.hom (fieldSpecMap F K) ≫ b.left := pullback.lift_fst _ _ _
  have hh := congrArg (fun q => q.left ≫ pullback.fst X.hom (fieldSpecMap F K)) h.symm
  simp only [Over.comp_left, Category.assoc, hp] at hh
  exact hh.trans (Category.assoc _ _ _).symm

theorem factor_map_proj (N : Model U V) (E : IntermediateField F K)
    (L : Model (baseChange E X) Y) (P : Model (baseChange E U) V)
    (hL : L.proj ≫ pullback.fst X.hom (fieldSpecMap F E) = M.proj)
    (hP : P.proj ≫ pullback.fst U.hom (fieldSpecMap F E) = N.proj)
    (a : V ⟶ Y) (b : U ⟶ X)
    (h : N.overIso.hom ≫ (Over.pullback (fieldSpecMap F K)).map b = a ≫ M.overIso.hom) :
    a.left ≫ L.proj = P.proj ≫ ((Over.pullback (fieldSpecMap F E)).map b).left := by
  apply pullback.hom_ext
  · have hp : ((Over.pullback (fieldSpecMap F E)).map b).left ≫
        pullback.fst X.hom (fieldSpecMap F E) =
        pullback.fst U.hom (fieldSpecMap F E) ≫ b.left := pullback.lift_fst _ _ _
    rw [Category.assoc, hL, Category.assoc, hp, ← Category.assoc P.proj, hP]
    exact M.proj_of_overIso_map N a b h
  · change (a.left ≫ L.proj) ≫ (baseChange E X).hom =
      (P.proj ≫ ((Over.pullback (fieldSpecMap F E)).map b).left) ≫ (baseChange E X).hom
    rw [Category.assoc, L.comm, ← Category.assoc a.left, Over.w,
      Category.assoc P.proj, Over.w, P.comm]

variable [GrpObj X] [GrpObj Y]

theorem factor_isMonHom (hm : IsMonHom M.overIso.hom) (E : IntermediateField F K)
    (L : Model (baseChange E X) Y)
    (hL : L.proj ≫ pullback.fst X.hom (fieldSpecMap F E) = M.proj) :
    IsMonHom L.overIso.hom := by
  constructor
  · obtain ⟨P, hP⟩ := (unitModel F K).factor E (baseChangeModel E _)
    rw [show (baseChangeModel E (𝟙_ (Over (Spec (.of F))))).proj =
      pullback.fst _ (fieldSpecMap F E) from Category.id_comp _] at hP
    have ha := M.factor_map_proj (unitModel F K) E L P hL hP η[Y] η[X]
      (IsMonHom.one_hom M.overIso.hom).symm
    have hb : η[Y].left ≫ L.proj = (unitModel E K).proj ≫ η[baseChange E X].left :=
      ha.trans ((congrArg (fun f => f ≫ ((Over.pullback (fieldSpecMap F E)).map η[X]).left)
        (compareUnit E P).symm).trans (Category.assoc _ _ _))
    exact (L.overIso_map (unitModel E K) η[Y] η[baseChange E X] hb).symm
  · obtain ⟨P, hP⟩ := M.squareModel.factor E (baseChangeModel E _)
    rw [show (baseChangeModel E (X ⊗ X)).proj =
      pullback.fst _ (fieldSpecMap F E) from Category.id_comp _] at hP
    have h : M.squareModel.overIso.hom ≫ (Over.pullback (fieldSpecMap F K)).map μ[X] =
        μ[Y] ≫ M.overIso.hom := by
      change ((M.overIso.hom ⊗ₘ M.overIso.hom) ≫
        LaxMonoidal.μ (Over.pullback (fieldSpecMap F K)) X X) ≫ _ = _
      rw [Category.assoc]
      exact (IsMonHom.mul_hom M.overIso.hom).symm
    have ha := M.factor_map_proj M.squareModel E L P hL hP μ[Y] μ[X] h
    have hb : μ[Y].left ≫ L.proj = L.squareModel.proj ≫ μ[baseChange E X].left :=
      ha.trans ((congrArg (fun f => f ≫ ((Over.pullback (fieldSpecMap F E)).map μ[X]).left)
        (M.compareSquare E L hL P hP).symm).trans (Category.assoc _ _ _))
    have hh := (L.overIso_map L.squareModel μ[Y] μ[baseChange E X] hb).symm
    change _ = ((L.overIso.hom ⊗ₘ L.overIso.hom) ≫
      LaxMonoidal.μ (Over.pullback (fieldSpecMap E K)) (baseChange E X) (baseChange E X)) ≫
      (Over.pullback (fieldSpecMap E K)).map μ[baseChange E X] at hh
    rw [Category.assoc] at hh
    exact hh

theorem factorGroupHom [IsCommMonObj X] (hm : IsMonHom M.overIso.hom)
    (E : IntermediateField F K) :
    ∃ L : Model (baseChange E X) Y,
      L.proj ≫ pullback.fst X.hom (fieldSpecMap F E) = M.proj ∧
      L.respectsAdd ∧ IsMonHom L.overIso.hom := by
  obtain ⟨L, hL⟩ := M.factor E (baseChangeModel E X)
  rw [show (baseChangeModel E X).proj =
    pullback.fst _ (fieldSpecMap F E) from Category.id_comp _] at hL
  have h := M.factor_isMonHom hm E L hL
  exact ⟨L, hL, L.respectsAdd_of_isMonHom h, h⟩

end Q484.Spread.Model
