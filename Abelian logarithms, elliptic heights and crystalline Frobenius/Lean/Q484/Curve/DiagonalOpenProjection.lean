import Q484.Curve.DiagonalOpenKernel
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

theorem affineConst_pull {A R : Type} [CommRing A] [CommRing R] (p : A →+* R)
    (U : (Spec (.of A)).Opens) (W : (Spec (.of R)).Opens)
    (hp : W ≤ (Spec.map (CommRingCat.ofHom p)) ⁻¹ᵁ U) (a : A) :
    (Spec.map (CommRingCat.ofHom p)).appLE U W hp (affineConst U a) =
      affineConst W (p a) := by
  let g := Spec.map (CommRingCat.ofHom p)
  have he : Scheme.Hom.appLE (𝟙 (Spec (.of A))) ⊤ U (by simp) ≫ g.appLE U W hp =
      g.appTop ≫ Scheme.Hom.appLE (𝟙 (Spec (.of R))) ⊤ W (by simp) := by
    rw [show g.appTop = g.appLE ⊤ ⊤ (by simp) from (Scheme.Hom.appLE_eq_app g (U := ⊤)).symm]
    refine (Scheme.Hom.appLE_comp_appLE g (𝟙 _) ⊤ U W (by simp) hp).trans ?_
    refine Eq.trans ?_ (Scheme.Hom.appLE_comp_appLE (𝟙 _) g ⊤ ⊤ W (by simp) (by simp)).symm
    have ht (x y : Spec (.of R) ⟶ Spec (.of A)) (h : x = y)
        (hx : W ≤ x ⁻¹ᵁ ⊤) (hy : W ≤ y ⁻¹ᵁ ⊤) :
        x.appLE ⊤ W hx = y.appLE ⊤ W hy := by subst y; rfl
    exact ht _ _ (by simp) _ _
  have h : g.appTop ((Scheme.ΓSpecIso (.of A)).inv a) = (Scheme.ΓSpecIso (.of R)).inv (p a) :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom p)).symm a
  exact (ConcreteCategory.congr_hom he ((Scheme.ΓSpecIso (.of A)).inv a)).trans
    (congrArg (fun b => Scheme.Hom.appLE (𝟙 (Spec (.of R))) ⊤ W (by simp) b) h)

private theorem affineConst_sub {R : Type} [CommRing R] (W : (Spec (.of R)).Opens) (x y : R) :
    affineConst W x - affineConst W y = affineConst W (x-y) := by
  unfold affineConst
  rw [map_sub]

variable {F A K : Type} [Field F] [CommRing A] [IsDomain A] [Algebra F A]
  [Field K] [Algebra F K] [Algebra A K] [IsScalarTower F A K] [IsFractionRing A K]
  [IsAlgClosed F] [CharZero K]

theorem affine_diagonal_open [IsNoetherianRing (A ⊗[F] A)]
    (hk : Algebra.trdeg F K ≤ 1) (D : Derivation F K K) (t : A)
    (ht : D (algebraMap A K t) = 1)
    (V : (Spec (.of (A ⊗[F] A))).Opens)
    (hv : Spec.map (CommRingCat.ofHom (affineMultiply F A).toRingHom)
      (⊥ : PrimeSpectrum A) ∈ V) :
    ∃ s : A ⊗[F] A, affineMultiply F A s ≠ 0 ∧ PrimeSpectrum.basicOpen s ≤ V ∧
      ∃ (U : (Spec (.of A)).Opens)
      (_basic : ∃ b : A, b ≠ 0 ∧ U = PrimeSpectrum.basicOpen b)
      (_hu : Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
        (⊥ : PrimeSpectrum (FractionRing A)) ∈ U)
      (hΔ : U ≤ (Spec.map (CommRingCat.ofHom (affineMultiply F A).toRingHom)) ⁻¹ᵁ
        PrimeSpectrum.basicOpen s)
      (hp : PrimeSpectrum.basicOpen s ≤ (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[F] A ⊗[F] A).toRingHom)) ⁻¹ᵁ U)
      (hq : PrimeSpectrum.basicOpen s ≤ (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft : A →ₐ[F] A ⊗[F] A).toRingHom)) ⁻¹ᵁ U),
      RingHom.ker ((Spec.map (CommRingCat.ofHom (affineMultiply F A).toRingHom)).appLE
        (PrimeSpectrum.basicOpen s) U hΔ).hom ≤ Ideal.span {
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
          A →ₐ[F] A ⊗[F] A).toRingHom)).appLE U (PrimeSpectrum.basicOpen s) hp (affineConst U t) -
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
          A →ₐ[F] A ⊗[F] A).toRingHom)).appLE U (PrimeSpectrum.basicOpen s) hq (affineConst U t)} := by
  obtain ⟨_,b,hb,hbV,_⟩ := chart_fraction V 0 _ hv
  have hb0 : affineMultiply F A b ≠ 0 := hb
  obtain ⟨a,ha,ha'⟩ := affine_diagonal_denominator hk D t ht
  let e := affineMultiply F A (a*b)
  let s := a*b*(e ⊗ₜ[F] (1 : A))*((1 : A) ⊗ₜ[F] e)
  have hes : affineMultiply F A s = e*e*e := by
    unfold s
    rw [map_mul,map_mul]
    simp [e,affineMultiply]
  have he0 : e ≠ 0 := by unfold e; rw [map_mul]; exact mul_ne_zero ha hb0
  have hsv : PrimeSpectrum.basicOpen s ≤ V := by
    unfold s
    rw [PrimeSpectrum.basicOpen_mul,PrimeSpectrum.basicOpen_mul,PrimeSpectrum.basicOpen_mul]
    exact le_trans (le_trans (le_trans inf_le_left inf_le_left) inf_le_right) hbV
  have h (x) (hx : x ∈ affineDiagonal F A) :
      (1 : A) ⊗ₜ[F] t - t ⊗ₜ[F] (1 : A) ∣ s*x := by
    have hm : s*x = (a*x)*(b*(e ⊗ₜ[F] (1 : A))*((1 : A) ⊗ₜ[F] e)) := by unfold s; ring
    rw [hm]
    exact dvd_mul_of_dvd_left (ha' x hx) _
  let U := PrimeSpectrum.basicOpen e
  have hu : Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
      (⊥ : PrimeSpectrum (FractionRing A)) ∈ U :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr he0
  have hΔ : U ≤ (Spec.map (CommRingCat.ofHom (affineMultiply F A).toRingHom)) ⁻¹ᵁ
      PrimeSpectrum.basicOpen s := by
    intro z hz
    change affineMultiply F A s ∉ z.asIdeal
    rw [hes]
    exact z.isPrime.mul_notMem (z.isPrime.mul_notMem hz hz) hz
  have hp : PrimeSpectrum.basicOpen s ≤ (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : A →ₐ[F] A ⊗[F] A).toRingHom)) ⁻¹ᵁ U := by
    unfold s
    rw [PrimeSpectrum.basicOpen_mul]
    exact inf_le_right
  have hq : PrimeSpectrum.basicOpen s ≤ (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : A →ₐ[F] A ⊗[F] A).toRingHom)) ⁻¹ᵁ U := by
    unfold s
    rw [PrimeSpectrum.basicOpen_mul,PrimeSpectrum.basicOpen_mul]
    exact le_trans inf_le_left inf_le_right
  refine ⟨s,by rw [hes]; exact mul_ne_zero (mul_ne_zero he0 he0) he0,hsv,U,⟨e,he0,rfl⟩,hu,hΔ,hp,hq,?_⟩
  rw [affineConst_pull,affineConst_pull]
  rw [affineConst_sub (R := A ⊗[F] A)]
  exact principal_kernel (affineMultiply F A).toRingHom s _ h U hu hΔ

end Q484.Curve





