import Q484.Geometry.KernelLift
import Q484.PositiveSection.Algebraic
import Q484.PositiveSection.Uniform
import Q484.PositiveSection.Lift
import Q484.Geometry.AmbientT2
import Q484.Geometry.AmbientCompact
import Q484.Geometry.KernelLift
import Q484.PositiveSection.Extension
import Q484.Geometry.TorsorDenominator
import Q484.Geometry.AmbientKernel
import Q484.Arch.ExponentialCover
import Q484.Geometry.PoleLog
import Q484.PositiveSection.Transport

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Arch
attribute [local instance] fieldPointTopology VectorExtension.ambientTopology
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}
set_option maxHeartbeats 2400000

theorem atlas_character_bound (hexp : complexExponential E exp)
    (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {J B I : Type} [Fintype J] [CommRing B] [Algebra K B] [Fintype I] (z : I → B)
    (X : J → Type) [∀ j, TopologicalSpace (X j)] [∀ j, CompactSpace (X j)] [∀ j, T2Space (X j)]
    (T : J → Over (Spec (.of K))) [∀ j, IsAffine (T j).left]
    (a : ∀ j, Γ((T j).left, ⊤)) (f : ∀ j, T j ⟶ A.variety)
    (s : ∀ j, poleOpen (T := T j) (a j) ⟶ E.total)
    (hs : ∀ j, s j ≫ E.projection = poleInclusion (T := T j) (a j) ≫ f j)
    (r : ∀ j, X j → (Over.mk (fieldSpecMap K ℂ) ⟶ T j)) (hr : ∀ j, Continuous (r j))
    (v : ∀ j, X j → ℂ) (hv : ∀ j, Continuous (v j)) (h : ∀ j, X j → ℂ)
    (hh : ∀ j x, ‖h j x‖ ≤ 1)
    (ha : ∀ j x, h j x = v j x * sectionScalar (T j) ℂ (a j) (r j x))
    (S : (B →ₐ[K] ℂ) → E.ambientPoints ℂ)
    (cover : ∀ φ, ∃ j x, ‖h j x‖ = ‖frame z φ‖ ∧
      liftedSection (E := E) (T := T j) (a j) (s j) (r j x) = S φ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (m : Fin n → ℤ) (R eta : ℝ), 0 ≤ R → 0 < eta →
      (∀ i, ‖(m i : ℂ)‖ ≤ R) → ∀ φ, eta ≤ ‖frame z φ‖ →
        ‖character e exp m (S φ)‖ ≤ Real.exp (C * R * (eta ^ d)⁻¹) := by
  letI := E.ambientT2Space ℂ
  letI := E.ambientLocallyCompactSpace (L := ℂ)
  obtain ⟨u, hu⟩ := hexp.kernelLift onto C good e
  refine uniform_chart_bound z e exp X h
    (fun j x => liftedSection (E := E) (T := T j) (a j) (s j) (r j x)) S cover ?_
  intro j
  exact affine_extension_bound (T := T j) hexp onto C good e ker (a j) (f j) (s j)
    (hs j) (r j) (hr j) (v j) (hv j) (h j) (hh j) (ha j) u hu
end Q484.PositiveSection

