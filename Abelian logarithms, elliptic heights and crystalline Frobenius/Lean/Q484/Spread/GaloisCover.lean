import Q484.Spread.GaloisCoverField
import Q484.Spread.GaloisAction

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Q484.Geometry
namespace Q484.Spread
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  (X : Over (Spec (.of F)))

private theorem proj_fst :
    (baseChangeModel K X).proj = pullback.fst X.hom (fieldSpecMap F K) :=
  Category.id_comp _

theorem galoisCover [Normal F K] {L : Type} [Field L]
    (a b : Spec (.of L) ⟶ (baseChange K X).left)
    (h : a ≫ (baseChangeModel K X).proj = b ≫ (baseChangeModel K X).proj) :
    ∃ σ : K ≃ₐ[F] K, a ≫ (galoisAction X σ).hom = b := by
  rw [proj_fst] at h
  obtain ⟨σ, hσ⟩ := conjugateSpecMaps (F := F) (K := K) (L := L)
    (a ≫ pullback.snd X.hom (fieldSpecMap F K))
    (b ≫ pullback.snd X.hom (fieldSpecMap F K)) (by
      rw [Category.assoc, Category.assoc, ← pullback.condition,
        ← Category.assoc, ← Category.assoc, h])
  refine ⟨σ, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, galoisAction_fst, h]
  · rw [Category.assoc, galoisAction_snd, ← Category.assoc]
    exact hσ

def galoisGraph (σ : K ≃ₐ[F] K) :
    (baseChange K X).left ⟶ pullback (baseChangeModel K X).proj (baseChangeModel K X).proj :=
  pullback.lift (𝟙 _) (galoisAction X σ).hom
    (by rw [Category.id_comp, proj_fst, galoisAction_fst])

@[reassoc] theorem galoisGraph_fst (σ : K ≃ₐ[F] K) :
    galoisGraph X σ ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _

@[reassoc] theorem galoisGraph_snd (σ : K ≃ₐ[F] K) :
    galoisGraph X σ ≫ pullback.snd _ _ = (galoisAction X σ).hom := pullback.lift_snd _ _ _

theorem galoisGraph_cover (K : Type) [Field K] [Algebra F K] [Normal F K]
    (X : Over (Spec (.of F)))
    (x : ↥(pullback (baseChangeModel K X).proj (baseChangeModel K X).proj : Scheme)) :
    ∃ σ : K ≃ₐ[F] K, x ∈ Set.range (galoisGraph X σ) := by
  let p := (baseChangeModel K X).proj
  let T : Scheme := pullback p p
  let t := T.fromSpecResidueField x
  obtain ⟨σ, hσ⟩ := galoisCover (K := K) X (L := T.residueField x)
    (t ≫ pullback.fst p p) (t ≫ pullback.snd p p)
    (by
      rw [Category.assoc, Category.assoc]
      exact congrArg (fun g => t ≫ g) (pullback.condition (f := p) (g := p)))
  have ht : (t ≫ pullback.fst p p) ≫ galoisGraph X σ = t := by
    apply pullback.hom_ext
    · rw [Category.assoc, galoisGraph_fst, Category.comp_id]
    · rw [Category.assoc, galoisGraph_snd, hσ]
  let u := (⊥ : PrimeSpectrum (T.residueField x))
  exact ⟨σ, (t ≫ pullback.fst p p) u, by
    rw [← Scheme.Hom.comp_apply, ht]
    exact T.fromSpecResidueField_apply x u⟩

end
end Q484.Spread
