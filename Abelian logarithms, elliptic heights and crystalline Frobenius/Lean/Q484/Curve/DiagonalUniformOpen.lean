import Q484.Curve.DiagonalPullbackOpen
import Q484.Curve.CurvePairData
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open scoped TensorProduct CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {F A K : Type} [Field F] [CommRing A] [IsDomain A] [Algebra F A]
  [Field K] [Algebra F K] [Algebra A K] [IsScalarTower F A K] [IsFractionRing A K]
  [IsAlgClosed F] [CharZero K]

theorem diagonal_uniform_open [IsNoetherianRing (A ⊗[F] A)]
    (hk : Algebra.trdeg F K ≤ 1) (D : Derivation F K K) (t : A)
    (ht : D (algebraMap A K t) = 1) (B : AbelianVariety F)
    {g : ℕ} (C : B.parameters (Fin g)) (morph : Over.mk (chartBase F A) ⟶ B.variety) :
    let X := Over.mk (chartBase F A)
    ∃ (U : (Spec (.of A)).Opens) (_basic : ∃ b : A, b ≠ 0 ∧ U = PrimeSpectrum.basicOpen b)
      (_hU : IsAffineOpen U)
      (_hu : Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
        (⊥ : PrimeSpectrum (FractionRing A)) ∈ U),
      ∀ (Z : Scheme.{0}) (π₁ π₂ : Z ⟶ X.left) (diff : Z ⟶ B.variety.left)
        (Δ : X.left ⟶ Z), IsPullback π₁ π₂ X.hom X.hom →
        Δ ≫ π₁ = 𝟙 _ → Δ ≫ π₂ = 𝟙 _ →
        (∀ (T : Over (Spec (.of F))) (u v : T ⟶ X) (q : T.left ⟶ Z),
          q ≫ π₁ = u.left → q ≫ π₂ = v.left →
          q ≫ diff = ((u ≫ morph) * (v ≫ morph)⁻¹).left) →
        ∃ (W : Z.Opens) (hp : W ≤ π₁ ⁻¹ᵁ U) (hq : W ≤ π₂ ⁻¹ᵁ U)
          (hD : W ≤ diff ⁻¹ᵁ C.U) (hΔ : U ≤ Δ ⁻¹ᵁ W),
          RingHom.ker (Δ.appLE W U hΔ).hom ≤ Ideal.span {
            π₁.appLE U W hp (affineConst U t) - π₂.appLE U W hq (affineConst U t)} := by
  let X := Over.mk (chartBase F A)
  let P := pullback X.hom X.hom
  let p : P ⟶ X.left := pullback.fst _ _
  let q : P ⟶ X.left := pullback.snd _ _
  let T := Over.mk (p ≫ X.hom)
  let u : T ⟶ X := Over.homMk p rfl
  let v : T ⟶ X := Over.homMk q pullback.condition.symm
  let d := pullback.lift (𝟙 X.left) (𝟙 X.left) (rfl : 𝟙 X.left ≫ X.hom = 𝟙 X.left ≫ X.hom)
  have dp : d ≫ p = 𝟙 _ := pullback.lift_fst _ _ _
  have dq : d ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  let f := (u ≫ morph) * (v ≫ morph)⁻¹
  have df : d ≫ f.left = X.hom ≫ B.origin.left := by
    let l : X ⟶ T := Over.homMk d
      (by change d ≫ p ≫ X.hom = _; rw [← Category.assoc,dp,Category.id_comp])
    let s : X ⟶ fieldSource F := Over.homMk X.hom (Category.comp_id _)
    have hu : l ≫ u = 𝟙 X := Over.OverMorphism.ext dp
    have hv : l ≫ v = 𝟙 X := Over.OverMorphism.ext dq
    have he : l ≫ f = s ≫ B.origin := by
      change l ≫ ((u ≫ morph) * (v ≫ morph)⁻¹) = s ≫ (1 : fieldSource F ⟶ B.variety)
      rw [MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc,← Category.assoc,hu,hv,
        mul_inv_cancel,MonObj.comp_one]
    exact congrArg (fun a : X ⟶ B.variety => a.left) he
  have hv : d (⊥ : PrimeSpectrum A) ∈ f.left ⁻¹ᵁ C.U := by
    change (d ≫ f.left) (⊥ : PrimeSpectrum A) ∈ C.U
    rw [df]
    change B.origin.left (X.hom (⊥ : PrimeSpectrum A)) ∈ C.U
    rw [show X.hom (⊥ : PrimeSpectrum A) = (⊥ : PrimeSpectrum F) from
      Subsingleton.elim (α := PrimeSpectrum F) _ _]
    exact C.he
  obtain ⟨W,hw,U,basic,hu,hd,hp,hq,hker⟩ := diagonal_pullback_open hk D t ht p q d
    (IsPullback.of_hasPullback X.hom X.hom) dp dq (f.left ⁻¹ᵁ C.U) hv
  have hU : IsAffineOpen U := by
    obtain ⟨b,_,hb⟩ := basic
    rw [hb, ← specBasic (.of A) b]
    exact (isAffineOpen_top (Spec (.of A))).basicOpen _
  refine ⟨U,basic,hU,hu,?_⟩
  intro Z π₁ π₂ diff Δ sq d₁ d₂ hdiff
  let e := sq.isoPullback.symm
  have ep : e.inv ≫ p = π₁ := sq.isoPullback_hom_fst
  have eq : e.inv ≫ q = π₂ := sq.isoPullback_hom_snd
  have ed : d ≫ e.hom = Δ := by
    apply sq.hom_ext
    · rw [Category.assoc, show e.hom ≫ π₁ = p from sq.isoPullback_inv_fst, dp,d₁]
    · rw [Category.assoc, show e.hom ≫ π₂ = q from sq.isoPullback_inv_snd, dq,d₂]
  have ef : e.hom ≫ diff = f.left :=
    hdiff T u v e.hom sq.isoPullback_inv_fst sq.isoPullback_inv_snd
  have hD : e.inv ⁻¹ᵁ W ≤ diff ⁻¹ᵁ C.U := by
    have h : e.inv ⁻¹ᵁ W ≤ e.inv ⁻¹ᵁ (f.left ⁻¹ᵁ C.U) := fun _ hx => hw hx
    rw [← ef, ← Scheme.Hom.comp_preimage, ← Category.assoc, e.inv_hom_id,
      Category.id_comp] at h
    exact h
  have hΔ : U ≤ Δ ⁻¹ᵁ (e.inv ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.comp_preimage, ← ed, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact hd
  have h₁ : e.inv ⁻¹ᵁ W ≤ π₁ ⁻¹ᵁ U := by
    rw [← ep, Scheme.Hom.comp_preimage]
    exact fun _ hx => hp hx
  have h₂ : e.inv ⁻¹ᵁ W ≤ π₂ ⁻¹ᵁ U := by
    rw [← eq, Scheme.Hom.comp_preimage]
    exact fun _ hx => hq hx
  exact ⟨_,h₁,h₂,hD,hΔ,diagonal_kernel_iso e p q d π₁ π₂ Δ ep eq ed U W
    (affineConst U t) hp hq hd hker h₁ h₂ hΔ⟩

end Q484.Curve
