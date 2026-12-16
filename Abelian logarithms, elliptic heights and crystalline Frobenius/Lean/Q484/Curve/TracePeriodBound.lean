import Q484.Curve.SigmaExponentialFinite
import Q484.Curve.SigmaComplementPolar
import Q484.Curve.TracePolarized
import Q484.Spread.Fpqc

namespace Q484.Curve
open Module Q484.Spread Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct Matrix
attribute [local instance] endRatAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
local notation "Ω" => AlgebraicClosure ℚ

theorem traceMilne (A : AbelianVariety ℚ) : A.MilneFiniteFlat := by
  intro n hn
  have he := sigmaMultiplicationEtale (baseChangeAbelian Ω A) n (by omega)
  rw [multiplication_base_change] at he
  have sq := baseChangeSquare (fieldSpecMap ℚ Ω) (A.multiplication n)
  have hq : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (pullback.fst A.variety.hom (fieldSpecMap ℚ Ω)) := by
    obtain ⟨⟨hs,hf⟩,hc⟩ := Model.field_fpqc ℚ Ω
    have t := (IsPullback.of_hasPullback A.variety.hom (fieldSpecMap ℚ Ω)).flip
    exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) t hs,
      MorphismProperty.of_isPullback (P := @Flat) t hf⟩,
      MorphismProperty.of_isPullback (P := @QuasiCompact) t hc⟩
  have et : Etale (A.multiplication n).left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq hq he
  exact ⟨(augmented_isogeny A A (A.multiplication n)).1,inferInstance⟩

theorem traceEndPeriodBound [Algebra Ω ℂ] (A : AbelianVariety Ω)
    (basis : Basis (Fin 1) Ω (lieSpace A.variety A.origin)) (E : SigmaExponential A basis) :
    Module.Finite ℤ ↥(fieldEndRing A Ω) ∧ finrank ℤ ↥(fieldEndRing A Ω) ≤ 2 := by
  letI := complexPadicAlgebra 2
  let emb := algebraMap Ω (PadicComplex 2)
  letI := E.finiteEnd 2 emb (sigmaMilneFiniteFlat A)
  obtain ⟨ρ,deriv⟩ := sigmaBasisDifferential A basis (sigmaMilneFiniteFlat A)
  have inj := sigmaBasisFaithful (PadicComplex 2) 2 A basis ρ deriv
  let M := Submodule.span ℤ (Set.range E.b)
  let m := fun z : fieldEndRing A Ω =>
    (algebraMap Ω ℂ).mapMatrix (LinearMap.toMatrix' (ρ (rationalTensor _ z)))
  have mem (z : fieldEndRing A Ω) : m z *ᵥ E.b 0 ∈ M := by
    obtain ⟨f,hf,rfl⟩ := fieldEnd_surjective A Ω z
    change (LinearMap.toMatrix' (ρ (rationalTensor _ (fieldEnd A Ω f)))).map
      (algebraMap Ω ℂ) *ᵥ E.b 0 ∈ M.toAddSubgroup
    unfold M
    rw [deriv,LinearMap.toMatrix'_toLin',Submodule.span_int_eq_addSubgroupClosure]
    exact E.stable f 0
  let r : fieldEndRing A Ω →+ M := {
    toFun z := ⟨m z *ᵥ E.b 0,mem z⟩
    map_zero' := by
      apply Subtype.ext
      change m 0 *ᵥ E.b 0 = 0
      unfold m
      rw [map_zero,map_zero,map_zero,map_zero,Matrix.zero_mulVec]
    map_add' := by
      intro u v
      apply Subtype.ext
      change m (u+v) *ᵥ E.b 0 = m u *ᵥ E.b 0 + m v *ᵥ E.b 0
      unfold m
      rw [map_add,map_add,map_add,map_add,Matrix.add_mulVec] }
  have nz : E.b 0 0 ≠ 0 := by
    intro hz
    apply E.b.ne_zero 0
    funext i
    rw [Subsingleton.elim i 0]
    exact hz
  have hi : Function.Injective r.toIntLinearMap := by
    intro u v h
    have eq : m u *ᵥ E.b 0 = m v *ᵥ E.b 0 := congrArg (fun z : M => z.val) h
    have el := congrFun eq 0
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_one] at el
    apply endTensorInjective (fieldEndRing A Ω) (geometricEndDivisible A (sigmaMilneFiniteFlat A))
    apply inj
    apply LinearMap.toMatrix'.injective
    ext i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    apply (algebraMap Ω ℂ).injective
    exact mul_right_cancel₀ nz el
  letI : Module.Finite ℤ ↥M := by unfold M; infer_instance
  refine ⟨inferInstance,(LinearMap.finrank_le_finrank_of_injective hi).trans ?_⟩
  exact (finrank_range_le_card (R := ℤ) (fun i => E.b i)).trans (by simp)

theorem traceEndComparison [DecidableEq Ω] (M : CounterModel) :
    ∃ r : fieldEndRing (powerBaseObject M.E) Ω →ₗ[ℤ] geometricEllipticEnd M.E (M.c.t Ω),
      Function.Surjective r := by
  let A := powerBaseObject M.E
  let t := M.c.t Ω
  let c := (extendedPoints M.E).symm.trans t
  let act := fun (f : A.variety ⟶ A.variety) (hf : IsMonHom f) =>
    (⟨geometricEllipticAction M.E t f hf,geometricEllipticAction_mem M.E t f hf⟩ :
      geometricEllipticEnd M.E t)
  have ev (f : A.variety ⟶ A.variety) (hf : IsMonHom f) (x : A.points) :
      (act f hf).val (c x) = c (Additive.ofMul (x.toMul ≫ f)) :=
    geometricEllipticAction_apply M.E t f hf x
  obtain ⟨r,hr⟩ : ∃ r : fieldEndRing A Ω →+* geometricEllipticEnd M.E t,
      ∀ (f : A.variety ⟶ A.variety) [hf : IsMonHom f], r (fieldEnd A Ω f) = act f hf := by
    refine fieldEndRepresentation A Ω (geometricEndDivisible A (sigmaMilneFiniteFlat A))
      (fun f hf => act f hf) ?_ ?_ ?_
    · apply Subtype.ext
      apply AddMonoidHom.ext
      intro y
      obtain ⟨x,rfl⟩ := c.surjective y
      change (act (𝟙 _) _).val (c x) = c x
      rw [ev,Category.comp_id]
      rfl
    · intro f g hf hg h
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro y
      obtain ⟨x,rfl⟩ := c.surjective y
      change (act (f*g) h).val (c x) = (act f hf).val (c x) + (act g hg).val (c x)
      rw [ev,ev,ev,MonObj.comp_mul]
      exact map_add c (Additive.ofMul (x.toMul ≫ f)) (Additive.ofMul (x.toMul ≫ g))
    · intro f g hf hg
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro y
      obtain ⟨x,rfl⟩ := c.surjective y
      change (act (g ≫ f) _).val (c x) = (act f hf).val ((act g hg).val (c x))
      rw [ev,ev,ev]
      exact congrArg (fun z => c (Additive.ofMul z)) (Category.assoc x.toMul g f).symm
  refine ⟨r.toAddMonoidHom.toIntLinearMap,?_⟩
  intro y
  obtain ⟨g,hg,eq⟩ := geometricEllipticEnd_exists M.E t y
  refine ⟨fieldEnd A Ω g,?_⟩
  change r (fieldEnd A Ω g) = y
  rw [hr]
  exact Subtype.ext eq.symm

end Q484.Curve
