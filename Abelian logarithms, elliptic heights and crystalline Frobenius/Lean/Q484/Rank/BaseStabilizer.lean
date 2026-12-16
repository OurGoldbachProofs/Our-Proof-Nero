import Q484.Geometry.Abelian
import Q484.Geometry.Galois

namespace Q484.Rank
open Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj

theorem equivariance_isClosed {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G X]
    (hop : ∀ x : X, IsOpen {g : G | g • x = x}) (u : X → X) :
    IsClosed {g : G | ∀ x, u (g • x) = g • u x} := by
  have hloc (g : G) (x : X) : ∀ᶠ t : G in 𝓝 g, t • x = g • x := by
    have h : Continuous (fun t : G => g⁻¹ * t) := continuous_const.mul continuous_id
    have hmem : g ∈ (fun t : G => g⁻¹ * t) ⁻¹' {s : G | s • x = x} := by
      simp
    filter_upwards [((hop x).preimage h).mem_nhds hmem] with t ht
    change (g⁻¹ * t) • x = x at ht
    rw [mul_smul] at ht
    exact (inv_smul_eq_iff.mp ht)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  change ¬ ∀ x, u (g • x) = g • u x at hg
  obtain ⟨x, hx⟩ := not_forall.mp hg
  filter_upwards [hloc g x, hloc g (u x)] with t ht hu
  intro he
  apply hx
  rw [← ht, ← hu]
  exact he x

theorem baseStabilizer_closed_of_open (A : AbelianVariety ℚ) (K : Type)
    [Field K] [CharZero K]
    (hop : ∀ x : A.pointsOver K, IsOpen {σ : K ≃ₐ[ℚ] K | σ • x = x})
    (u : AddMonoid.End (A.pointsOver K)) :
    IsClosed {σ : K ≃ₐ[ℚ] K | ∀ x, u (σ • x) = σ • u x} :=
  equivariance_isClosed hop u

open CategoryTheory AlgebraicGeometry

variable (K : Type) [Field K] [CharZero K] [Algebra.IsIntegral ℚ K]

theorem affine_fixed_eventually {R : CommRingCat.{0}} (a : CommRingCat.of ℚ ⟶ R)
    (ha : a.hom.FiniteType) (b : R ⟶ CommRingCat.of K) :
    ∀ᶠ σ : K ≃ₐ[ℚ] K in 𝓝 1,
      b ≫ CommRingCat.ofHom σ.toRingEquiv.toRingHom = b := by
  letI := a.hom.toAlgebra
  let φ : R →ₐ[ℚ] K :=
    { b.hom with
      commutes' := fun q => DFunLike.congr_fun
        (Subsingleton.elim (b.hom.comp (algebraMap ℚ R)) (algebraMap ℚ K)) q }
  have hft : Algebra.FiniteType ℚ R := ha
  obtain ⟨s, hs⟩ := hft.out
  have he : ∀ᶠ σ : K ≃ₐ[ℚ] K in 𝓝 1, ∀ z ∈ s, σ (φ z) = φ z := by
    rw [Filter.eventually_all_finset]
    intro z _
    exact (stabilizer_isOpen_of_isIntegral (K := ℚ) (φ z)).mem_nhds
      (show (1 : K ≃ₐ[ℚ] K) • φ z = φ z from one_smul _ _)
  filter_upwards [he] with σ hσ
  have hh : σ.toAlgHom.comp φ = φ := AlgHom.ext_of_adjoin_eq_top hs hσ
  ext z
  exact DFunLike.congr_fun hh z

theorem point_fixed_eventually (A : AbelianVariety ℚ) (x : A.pointsOver K) :
    ∀ᶠ σ : K ≃ₐ[ℚ] K in 𝓝 1, σ • x = x := by
  let X := A.variety.left
  let p : X := x.toMul.left (⊥ : PrimeSpectrum K)
  let U := (X.affineCover.f (X.affineCover.idx p)).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have hr : Set.range x.toMul.left ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    have hz : z = (⊥ : PrimeSpectrum K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [hz]
    exact X.affineCover.covers p
  let y := IsOpenImmersion.lift hU.fromSpec x.toMul.left hr
  have hy : y ≫ hU.fromSpec = x.toMul.left := IsOpenImmersion.lift_fac _ _ _
  let a := Spec.preimage (hU.fromSpec ≫ A.variety.hom)
  have ha : LocallyOfFiniteType (Spec.map a) := by
    unfold a
    rw [Spec.map_preimage]
    infer_instance
  have hft : a.hom.FiniteType := HasRingHomProperty.Spec_iff.mp ha
  filter_upwards [affine_fixed_eventually K a hft (Spec.preimage y)] with σ hσ
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ x.toMul.left = x.toMul.left
  have he := congrArg Spec.map hσ
  rw [Spec.map_comp, Spec.map_preimage] at he
  rw [← hy, ← Category.assoc, he]

theorem baseStabilizer_closed (A : AbelianVariety ℚ)
    (u : AddMonoid.End (A.pointsOver K)) :
    IsClosed {σ : K ≃ₐ[ℚ] K | ∀ x, u (σ • x) = σ • u x} := by
  refine baseStabilizer_closed_of_open A K ?_ u
  intro x
  rw [isOpen_iff_mem_nhds]
  intro σ hσ
  change σ • x = x at hσ
  have h : Continuous (fun τ : K ≃ₐ[ℚ] K => σ⁻¹ * τ) := continuous_const.mul continuous_id
  have ht : Tendsto (fun τ : K ≃ₐ[ℚ] K => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    simpa only [ContinuousAt, inv_mul_cancel] using (h.continuousAt (x := σ))
  filter_upwards [ht.eventually (point_fixed_eventually K A x)] with τ hτ
  change (σ⁻¹ * τ) • x = x at hτ
  rw [mul_smul] at hτ
  exact (inv_smul_eq_iff.mp hτ).trans hσ

end Q484.Rank
