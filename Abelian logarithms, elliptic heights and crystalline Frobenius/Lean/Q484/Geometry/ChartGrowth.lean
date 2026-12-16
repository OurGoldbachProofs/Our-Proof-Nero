import Q484.Geometry.ChartSectionPole
import Q484.Geometry.ChangeProjectivePoint
import Q484.PositiveSection.Projective

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped CategoryTheory.MonObj Classical
namespace Q484.Geometry
open Q484.Projection.ProjectiveChart Q484.PositiveSection Q484.Arch Q484.Readout
    Q484.TangentBase Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}

theorem projective_section_growth (hexp : complexExponential E exp)
    (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (P : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ z : Fin n → ℂ, exp (P z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {J : Type} [Fintype J] [DecidableEq J]
    (e : A.variety.left ⟶ space J K) [IsClosedImmersion e] (i : J)
    [∀ j, Algebra K Γ(A.variety.left, e ⁻¹ᵁ U K j)]
    (hbase : ∀ j, ((affine_U K j).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K j).ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, e ⁻¹ᵁ U K j))))
    (q : ∀ j, poly K j →ₐ[K] Γ(A.variety.left, e ⁻¹ᵁ U K j))
    (hq : ∀ j p, q j p = e.app (U K j) (chartEquiv K j p))
    (hqSurj : ∀ j, Function.Surjective (q j))
    (s : (e ⁻¹ᵁ U K i).toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = (e ⁻¹ᵁ U K i).ι)
    (S : (Γ(A.variety.left, e ⁻¹ᵁ U K i) →ₐ[K] ℂ) → E.ambientPoints ℂ)
    (hS : ∀ φ, (S φ).toMul.left =
      (specFamily φ).left ≫ ((affine_U K i).preimage e).isoSpec.inv ≫ s) :
    ∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ (m : Fin n → ℤ) (M eta : ℝ), 0 ≤ M → 0 < eta →
      (∀ k, ‖(m k : ℂ)‖ ≤ M) → ∀ φ, eta ≤ ‖frame (fun k => q i (X k)) φ‖ →
        ‖character P exp m (S φ)‖ ≤ Real.exp (B * M * (eta ^ d)⁻¹) := by
  refine projective_character_bound hexp onto C good P ker i (fun k => q i (X k))
    (fun j => Γ(A.variety.left, e ⁻¹ᵁ U K j)) q hqSurj
    (fun j => projectiveChartMap A.variety e j (hbase j))
    (fun j => E.chartPole e i j (hbase j) (q j) (hq j) s hs)
    (fun j => E.chartPole_project e i j (hbase j) (q j) (hq j) s hs) S ?_
  intro φ r hi hr j hj
  obtain ⟨ψ,hψ,hx⟩ := changeProjectivePoint A.variety e hbase q hq i φ r hi hr j hj
  refine ⟨ψ,hψ,?_⟩
  have hn : Option.elim (omitted i j) (1 : ℂ) (fun k => ψ (q j (X k))) ≠ 0 := by
    by_cases h : i = j
    · simp [omitted, h, Option.elim]
    · simp [omitted, h, Option.elim, hψ, hi, hj]
  let y := (specFamily φ).left ≫ ((affine_U K i).preimage e).isoSpec.inv
  have hy : y ≫ (e ⁻¹ᵁ U K i).ι =
      (specFamily ψ).left ≫ ((affine_U K j).preimage e).fromSpec := by
    unfold y
    rw [Category.assoc, hx]
    rfl
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact (E.chartPole_agreement e i j (hbase j) (q j) (hq j) s hs ψ hn y hy).trans
    ((Category.assoc _ _ _).trans (hS φ).symm)

end Q484.Geometry


