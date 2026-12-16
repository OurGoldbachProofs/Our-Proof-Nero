import Q484.Spread.FpqcHom
import Q484.Spread.GaloisCover

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Q484.Geometry
namespace Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Normal F K]
  {X Y : Over (Spec (.of F))}

/-- An equivariant map descends when the overlap is reduced and the target
is separated. Each residual pair lies on a single Galois graph. -/
theorem galoisHom [IsSeparated Y.hom]
    [AlgebraicGeometry.IsReduced (pullback (baseChangeModel K X).proj (baseChangeModel K X).proj)]
    (f : baseChange K X ⟶ baseChange K Y)
    (h : ∀ σ : K ≃ₐ[F] K, (galoisAction X σ).hom ≫ f.left =
      f.left ≫ (galoisAction Y σ).hom) :
    ∃! g : X ⟶ Y, (Over.pullback (fieldSpecMap F K)).map g = f := by
  apply fpqcHom K f
  let p := (baseChangeModel K X).proj
  let T : Scheme := pullback p p
  have hbase : (f.left ≫ (baseChangeModel K Y).proj) ≫ Y.hom = p ≫ X.hom := by
    rw [Category.assoc, Model.comm, ← Category.assoc, Over.w]
    exact (baseChangeModel K X).comm.symm
  refine ext_of_fromSpecResidueField_eq _ _ Y.hom Set.univ dense_univ ?_ ?_
  · intro x _
    let t := T.fromSpecResidueField x
    obtain ⟨σ, hσ⟩ := galoisCover (K := K) X (L := T.residueField x)
      (t ≫ pullback.fst p p) (t ≫ pullback.snd p p)
      (by
        rw [Category.assoc, Category.assoc]
        exact congrArg (fun g => t ≫ g) (pullback.condition (f := p) (g := p)))
    have hY : (galoisAction Y σ).hom ≫ (baseChangeModel K Y).proj =
        (baseChangeModel K Y).proj := by
      rw [show (baseChangeModel K Y).proj =
        pullback.fst _ (fieldSpecMap F K) from Category.id_comp _]
      exact galoisAction_fst Y σ
    change t ≫ pullback.fst p p ≫ _ = t ≫ pullback.snd p p ≫ _
    rw [← Category.assoc t, ← Category.assoc t (pullback.snd p p), ← hσ,
      Category.assoc (t ≫ pullback.fst p p), ← Category.assoc (galoisAction X σ).hom,
      h σ, Category.assoc f.left, hY]
  · rw [Category.assoc (pullback.fst _ _), Category.assoc (pullback.snd _ _), hbase,
      ← Category.assoc (pullback.fst p p) p, ← Category.assoc (pullback.snd p p) p,
      pullback.condition]

end Q484.Spread
