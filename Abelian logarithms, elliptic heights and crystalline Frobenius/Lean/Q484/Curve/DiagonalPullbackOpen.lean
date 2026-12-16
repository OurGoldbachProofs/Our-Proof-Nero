import Q484.Curve.DiagonalSpecPullback
import Q484.Curve.DiagonalOpenIso
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Local
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {F A K : Type} [Field F] [CommRing A] [IsDomain A] [Algebra F A]
  [Field K] [Algebra F K] [Algebra A K] [IsScalarTower F A K] [IsFractionRing A K]
  [IsAlgClosed F] [CharZero K]

theorem diagonal_pullback_open [IsNoetherianRing (A ⊗[F] A)]
    (hk : Algebra.trdeg F K ≤ 1) (D : Derivation F K K) (t : A)
    (ht : D (algebraMap A K t) = 1)
    {Z : Scheme.{0}} (p q : Z ⟶ Spec (.of A)) (Δ : Spec (.of A) ⟶ Z)
    (sq : IsPullback p q (chartBase F A) (chartBase F A))
    (dp : Δ ≫ p = 𝟙 _) (dq : Δ ≫ q = 𝟙 _)
    (V : Z.Opens) (hv : Δ (⊥ : PrimeSpectrum A) ∈ V) :
    ∃ (W : Z.Opens) (_hw : W ≤ V) (U : (Spec (.of A)).Opens)
      (_basic : ∃ b : A, b ≠ 0 ∧ U = PrimeSpectrum.basicOpen b)
      (_hu : Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
        (⊥ : PrimeSpectrum (FractionRing A)) ∈ U)
      (hΔ : U ≤ Δ ⁻¹ᵁ W) (hp : W ≤ p ⁻¹ᵁ U) (hq : W ≤ q ⁻¹ᵁ U),
      RingHom.ker (Δ.appLE W U hΔ).hom ≤ Ideal.span {
        p.appLE U W hp (affineConst U t) - q.appLE U W hq (affineConst U t)} := by
  let a := diagonalSpecPullback F A
  let e := a.isoPullback ≪≫ sq.isoPullback.symm
  have ep : e.inv ≫ diagRight F A = p := by
    change (sq.isoPullback.hom ≫ a.isoPullback.inv) ≫ _ = _
    rw [Category.assoc, a.isoPullback_inv_fst, sq.isoPullback_hom_fst]
  have eq : e.inv ≫ diagLeft F A = q := by
    change (sq.isoPullback.hom ≫ a.isoPullback.inv) ≫ _ = _
    rw [Category.assoc, a.isoPullback_inv_snd, sq.isoPullback_hom_snd]
  have ed : diagSpec F A ≫ e.hom = Δ := by
    apply sq.hom_ext
    · rw [dp, ← ep, Category.assoc, ← Category.assoc e.hom, e.hom_inv_id,
        Category.id_comp, diagSpec_right]
    · rw [dq, ← eq, Category.assoc, ← Category.assoc e.hom, e.hom_inv_id,
        Category.id_comp, diagSpec_left]
  have h : diagSpec F A (⊥ : PrimeSpectrum A) ∈ e.hom ⁻¹ᵁ V := by
    rw [← ed] at hv
    exact hv
  obtain ⟨s,_,hs,U,basic,hu,hd,hr,hl,hker⟩ :=
    affine_diagonal_open hk D t ht (e.hom ⁻¹ᵁ V) h
  let W := PrimeSpectrum.basicOpen s
  have hw : e.inv ⁻¹ᵁ W ≤ V := by
    have h' : e.inv ⁻¹ᵁ W ≤ e.inv ⁻¹ᵁ (e.hom ⁻¹ᵁ V) := fun _ hx => hs hx
    rw [← Scheme.Hom.comp_preimage, e.inv_hom_id] at h'
    exact h'
  have hΔ : U ≤ Δ ⁻¹ᵁ (e.inv ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.comp_preimage, ← ed, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact hd
  have hp : e.inv ⁻¹ᵁ W ≤ p ⁻¹ᵁ U := by
    rw [← ep, Scheme.Hom.comp_preimage]
    exact fun _ hx => hr hx
  have hq : e.inv ⁻¹ᵁ W ≤ q ⁻¹ᵁ U := by
    rw [← eq, Scheme.Hom.comp_preimage]
    exact fun _ hx => hl hx
  exact ⟨_,hw,U,basic,hu,hΔ,hp,hq,diagonal_kernel_iso e _ _ _ p q Δ ep eq ed U W
    (affineConst U t) hr hl hd hker hp hq hΔ⟩

end Q484.Curve
