import Q484.Projection.GGKPiece
import Q484.Projection.GGKChart
import Q484.Projection.GGKCover

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.AddChange
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [Fintype J]
  {A : AbelianVariety K}


variable (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (g : A.variety.left ⟶ space J K) [IsClosedImmersion g]
    (hg : g ≫ projection J K = A.variety.hom)

include he hg in
theorem ggk_pair (i : I) (j : J) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (y : A.pointsOver F)
        (hi : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i)
        (hj : y.toMul.left (⊥ : PrimeSpectrum F) ∈ g ⁻¹ᵁ U K j),
        affineHeight (pivotRatios g j y hj) ≤ D * max 0 (affineHeight (pivotRatios e i y hi)) + B := by
  have : QuasiSeparatedSpace A.variety.left := quasiSeparatedSpace_of_quasiSeparated A.variety.hom
  obtain ⟨z,hz,hze⟩ := ggk_chart (A := A) e he i
  obtain ⟨s,_,hse⟩ := ggk_chart (A := A) g hg j
  have hW := (affine_U K i).preimage e
  obtain ⟨m,r,hr,hcov⟩ := ggk_cover hW ((affine_U K j).preimage g)
  let P (k : Fin m) (B D : ℝ) := ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (y : A.pointsOver F)
      (hi : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i)
      (hj : y.toMul.left (⊥ : PrimeSpectrum F) ∈ g ⁻¹ᵁ U K j),
      y.toMul.left (⊥ : PrimeSpectrum F) ∈ A.variety.left.basicOpen (r k) →
      affineHeight (pivotRatios g j y hj) ≤ D * max 0 (affineHeight (pivotRatios e i y hi)) + B
  have hp (k : Fin m) : ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ P k B D := by
    obtain ⟨B,D,hB,hD,h⟩ := ggk_piece (A := A) hW (r k) (hr k) z hz s
    refine ⟨B,D,hB,hD,?_⟩
    intro F _ _ _ y hi hj hy
    rw [← hse F y hj, ← hze F y hi]
    exact h F y hi hj hy
  have hm : ∀ k B D B' D', B ≤ B' → D ≤ D' → P k B D → P k B' D' := by
    intro k B D B' D' hb hd h F _ _ _ y hi hj hy
    exact (h F y hi hj hy).trans (add_le_add (mul_le_mul_of_nonneg_right hd (le_max_left _ _)) hb)
  obtain ⟨B,D,hB,hD,h⟩ := ggk_uniform P hp hm
  refine ⟨B,D,hB,hD,?_⟩
  intro F _ _ _ y hi hj
  obtain ⟨k,hk⟩ := hcov _ hi hj
  exact h k F y hi hj hk

include he hg in
theorem ggk_height :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧
      ∀ (i : I) (j : J) (F : Type) [Field F] [NumberField F] [Algebra K F] (y : A.pointsOver F)
        (hi : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i)
        (hj : y.toMul.left (⊥ : PrimeSpectrum F) ∈ g ⁻¹ᵁ U K j),
        affineHeight (pivotRatios g j y hj) ≤ D * max 0 (affineHeight (pivotRatios e i y hi)) + B := by
  let P (k : I × J) (B D : ℝ) := ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (y : A.pointsOver F)
      (hi : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K k.1)
      (hj : y.toMul.left (⊥ : PrimeSpectrum F) ∈ g ⁻¹ᵁ U K k.2),
      affineHeight (pivotRatios g k.2 y hj) ≤ D * max 0 (affineHeight (pivotRatios e k.1 y hi)) + B
  have hm : ∀ k B D B' D', B ≤ B' → D ≤ D' → P k B D → P k B' D' := by
    intro k B D B' D' hb hd h F _ _ _ y hi hj
    exact (h F y hi hj).trans (add_le_add (mul_le_mul_of_nonneg_right hd (le_max_left _ _)) hb)
  obtain ⟨B,D,hB,hD,h⟩ := ggk_uniform P
    (fun k => ggk_pair (A := A) e he g hg k.1 k.2) hm
  exact ⟨B,D,hB,hD,fun i j => h (i,j)⟩

end Q484.AddChange
