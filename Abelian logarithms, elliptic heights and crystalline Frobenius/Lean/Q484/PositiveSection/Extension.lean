import Q484.Geometry.AmbientKernel
import Q484.Arch.ExponentialCover
import Q484.Geometry.PoleLog
import Q484.PositiveSection.Transport

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Arch
attribute [local instance] VectorExtension.ambientTopology
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}
set_option maxHeartbeats 2400000

theorem extension_bound (hexp : complexExponential E exp)
    (onto : Function.Surjective exp) [T2Space (E.ambientPoints ℂ)]
    [LocallyCompactSpace (E.ambientPoints ℂ)]
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (b : X → E.ambientPoints ℂ) (hb : Continuous b)
    (h : X → ℂ) (hh : ∀ x, ‖h x‖ ≤ 1) (s : X → E.ambientPoints ℂ)
    (q : X → Fin E.degree → ℂ) (hq : Continuous q)
    (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hu : ∀ v, exp (e (u v)) = E.ambientKernel ℂ v) (d : ℕ)
    (hs : ∀ x, h x ≠ 0 → s x = b x + E.ambientKernel ℂ ((h x ^ d)⁻¹ • q x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : Fin n → ℤ) (R eta : ℝ), 0 ≤ R → 0 < eta →
      (∀ i, ‖(m i : ℂ)‖ ≤ R) → ∀ x, eta ≤ ‖h x‖ →
        ‖character e exp m (s x)‖ ≤ Real.exp (C * R * (eta ^ d)⁻¹) := by
  obtain ⟨J, hJ, D, l, hD, cover, hl, he⟩ := hexp.compactLift onto C good e b hb
  refine pole_log_bound e exp ker D hD h hh s (fun j x i => l j i x) (fun _ => q)
    (fun j => continuousOn_pi.mpr (hl j)) (fun _ => hq.continuousOn)
    u (E.ambientKernel ℂ) hu d ?_
  intro x hx
  obtain ⟨j, hj⟩ := cover x
  exact ⟨j, hj, by rw [hs x hx, he j x hj]⟩
end Q484.PositiveSection


