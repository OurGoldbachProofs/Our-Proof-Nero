import Q484.Curve.FieldProjectionDescent
import Q484.Curve.MixedModel
import Q484.Curve.MultiFactorDescent

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {k K I : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K]
  (A : I → AbelianVariety K) (B : I → AbelianVariety k)
  (e : ∀ j, (A j).variety ≅ ambientBase (B j).variety K)
  [∀ j, IsMonHom (e j).hom] [∀ j, IsMonHom (e j).inv]



theorem modelHomDescent (i j : I) (f : (A i).variety ⟶ (A j).variety) [IsMonHom f]
    (h : letI : ∀ j, DistribMulAction (K ≃ₐ[k] K) (A j).points := fun j => modelAction (A j) (B j) (e j)
         ∀ (σ : K ≃ₐ[k] K) t, geomPointHom (A i) (A j) f (σ • t) =
      σ • geomPointHom (A i) (A j) f t) :
    ∃ g : (B i).variety ⟶ (B j).variety, IsMonHom g ∧
      ∀ x : (A i).points, (modelPointEquiv (A j) (B j) (e j)
        (geomPointHom (A i) (A j) f x)).toMul =
        (modelPointEquiv (A i) (B i) (e i) x).toMul ≫ g := by
  letI : ∀ j, DistribMulAction (K ≃ₐ[k] K) (A j).points := fun j => modelAction (A j) (B j) (e j)
  let u := (e i).inv ≫ f ≫ (e j).hom
  have : IsMonHom u := by unfold u; infer_instance
  let b := fun i => modelPointEquiv (A i) (B i) (e i)
  let q := geomPointHom (A i) (A j) f
  have hu (x : (B i).pointsOver K) :
      fieldPointAction (B i) (B j) K u x = b j (q ((b i).symm x)) := by
    change Additive.ofMul (ambientForgetPoint (ambientBasePoint x.toMul ≫ u)) =
      Additive.ofMul (ambientForgetPoint (((ambientBasePoint x.toMul ≫ (e i).inv) ≫ f) ≫ (e j).hom))
    simp only [u, Category.assoc]
  have he (σ : K ≃ₐ[k] K) (x : (B i).pointsOver K) :
      fieldPointAction (B i) (B j) K u (σ • x) = σ • fieldPointAction (B i) (B j) K u x := by
    have hh := h σ ((b i).symm x)
    change q ((b i).symm (σ • b i ((b i).symm x))) =
      (b j).symm (σ • b j (q ((b i).symm x))) at hh
    rw [AddEquiv.apply_symm_apply] at hh
    rw [hu, hu, hh, AddEquiv.apply_symm_apply]
  obtain ⟨g,hg,eg⟩ := fieldProjectionDescent (B i) (B j) K u he
  refine ⟨g,hg,fun x => ?_⟩
  have hx := hu (b i x)
  rw [AddEquiv.symm_apply_apply, ← eg] at hx
  change (b j (q x)).toMul = (b i x).toMul ≫ g
  rw [← hx]
  apply Over.OverMorphism.ext
  change ((ambientBasePoint (b i x).toMul).left ≫
    ((Over.pullback (fieldSpecMap k K)).map g).left) ≫ pullback.fst _ _ =
      (b i x).toMul.left ≫ g.left
  rw [Category.assoc, show ((Over.pullback (fieldSpecMap k K)).map g).left ≫
    pullback.fst (B j).variety.hom (fieldSpecMap k K) =
    pullback.fst (B i).variety.hom (fieldSpecMap k K) ≫ g.left from pullback.lift_fst _ _ _,
    ← Category.assoc, ambientBasePoint_fst]


theorem modelOrthogonal
    (orth : ∀ i j, i ≠ j → ∀ g : (B i).variety ⟶ (B j).variety, ∀ [IsMonHom g], g = 1) :
    letI : ∀ j, DistribMulAction (K ≃ₐ[k] K) (A j).points := fun j => modelAction (A j) (B j) (e j)
    fixedOrthogonalFactors A (K ≃ₐ[k] K) := by
  letI : ∀ j, DistribMulAction (K ≃ₐ[k] K) (A j).points := fun j => modelAction (A j) (B j) (e j)
  intro i j hij f _ h
  obtain ⟨g,hg,eg⟩ := modelHomDescent A B e i j f h
  have : IsMonHom g := hg
  apply AddMonoidHom.ext
  intro x
  apply (modelPointEquiv (A j) (B j) (e j)).injective
  rw [AddMonoidHom.zero_apply, map_zero]
  apply Additive.toMul.injective
  rw [eg, orth i j hij g, MonObj.comp_one]
  rfl

variable {D M : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, AddCommGroup (M i)]
  [∀ i, Module (D i) (M i)]
  (r : ∀ i (g : (B i).variety ⟶ (B i).variety) [IsMonHom g], D i)

def modelRep (i : I) (f : (A i).variety ⟶ (A i).variety) [IsMonHom f]
    (h : letI : ∀ j, DistribMulAction (K ≃ₐ[k] K) (A j).points := fun j => modelAction (A j) (B j) (e j)
         ∀ (σ : K ≃ₐ[k] K) t, geomPointHom (A i) (A i) f (σ • t) =
           σ • geomPointHom (A i) (A i) f t) : D i :=
  let d := modelHomDescent A B e i i f h
  @r i d.choose d.choose_spec.1

theorem modelFaithful
    (faith : ∀ i (u v : (B i).variety ⟶ (B i).variety) [IsMonHom u] [IsMonHom v],
      r i u = r i v → u = v) :
    letI : ∀ j, DistribMulAction (K ≃ₐ[k] K) (A j).points := fun j => modelAction (A j) (B j) (e j)
    ∀ i (f g : (A i).variety ⟶ (A i).variety) [IsMonHom f] [IsMonHom g],
      ∀ (ef : ∀ (σ : K ≃ₐ[k] K) t, geomPointHom (A i) (A i) f (σ • t) = σ • geomPointHom (A i) (A i) f t)
        (eg : ∀ (σ : K ≃ₐ[k] K) t, geomPointHom (A i) (A i) g (σ • t) = σ • geomPointHom (A i) (A i) g t),
      modelRep A B e r i f ef = modelRep A B e r i g eg →
        geomPointHom (A i) (A i) f = geomPointHom (A i) (A i) g := by
  intro i f g _ _ ef eg h
  let u := modelHomDescent A B e i i f ef
  let v := modelHomDescent A B e i i g eg
  have eq := @faith i u.choose v.choose u.choose_spec.1 v.choose_spec.1 h
  apply AddMonoidHom.ext
  intro x
  apply (modelPointEquiv (A i) (B i) (e i)).injective
  apply Additive.toMul.injective
  rw [u.choose_spec.2, v.choose_spec.2, eq]

theorem modelAct (rat : ∀ i, (B i).points → M i)
    (incl : ∀ i, (B i).points →+ (A i).points)
    (base : ∀ i x, (modelPointEquiv (A i) (B i) (e i) (incl i x)).toMul =
      (Over.homMk (fieldSpecMap k K) (by simp [fieldSource]) : Over.mk (fieldSpecMap k K) ⟶ fieldSource k) ≫ x.toMul)
    (act : ∀ i (g : (B i).variety ⟶ (B i).variety) [IsMonHom g] x,
      rat i (geomPointHom (B i) (B i) g x) = r i g • rat i x) :
    letI : ∀ j, DistribMulAction (K ≃ₐ[k] K) (A j).points := fun j => modelAction (A j) (B j) (e j)
    ∀ i (f : (A i).variety ⟶ (A i).variety) [IsMonHom f]
      (ef : ∀ (σ : K ≃ₐ[k] K) t, geomPointHom (A i) (A i) f (σ • t) = σ • geomPointHom (A i) (A i) f t)
      (z : (B i).points), ∃ w : (B i).points, incl i w = geomPointHom (A i) (A i) f (incl i z) ∧
        rat i w = modelRep A B e r i f ef • rat i z := by
  intro i f _ ef z
  let u := modelHomDescent A B e i i f ef
  have : IsMonHom u.choose := u.choose_spec.1
  refine ⟨geomPointHom (B i) (B i) u.choose z, ?_, act i u.choose z⟩
  apply (modelPointEquiv (A i) (B i) (e i)).injective
  apply Additive.toMul.injective
  rw [u.choose_spec.2, base, base, Category.assoc]
  rfl

end
end Q484.Curve

