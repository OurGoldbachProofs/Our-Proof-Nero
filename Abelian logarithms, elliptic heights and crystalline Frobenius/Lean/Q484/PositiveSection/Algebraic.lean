import Q484.PositiveSection.Lift
import Q484.Geometry.AmbientT2
import Q484.Geometry.AmbientCompact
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

theorem affine_extension_bound (hexp : complexExponential E exp)
    (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {T : Over (Spec (.of K))} [IsAffine T.left]
    (a : Γ(T.left, ⊤)) (f : T ⟶ A.variety) (s : poleOpen (T := T) a ⟶ E.total)
    (hs : s ≫ E.projection = poleInclusion (T := T) a ≫ f)
    (r : X → (Over.mk (fieldSpecMap K ℂ) ⟶ T)) (hr : Continuous r)
    (v : X → ℂ) (hv : Continuous v) (h : X → ℂ)
    (hh : ∀ x, ‖h x‖ ≤ 1) (ha : ∀ x, h x = v x * sectionScalar T ℂ a (r x))
    (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hu : ∀ w, exp (e (u w)) = E.ambientKernel ℂ w) :
    ∃ N : ℕ, ∀ d ≥ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : Fin n → ℤ) (R eta : ℝ), 0 ≤ R → 0 < eta →
      (∀ i, ‖(m i : ℂ)‖ ≤ R) → ∀ x, eta ≤ ‖h x‖ →
        ‖character e exp m (liftedSection (E := E) (T := T) a s (r x))‖ ≤ Real.exp (C * R * (eta ^ d)⁻¹) := by
  letI := E.ambientT2Space ℂ
  letI := E.ambientLocallyCompactSpace (L := ℂ)
  obtain ⟨b, _, N, hb⟩ := E.affine_torsor_pole a f s hs ℂ
  refine ⟨N, fun d hd => ?_⟩
  obtain ⟨q, hq, he⟩ := hb d hd
  refine extension_bound hexp onto C good e ker (fun x => Additive.ofMul (r x ≫ b))
    ((fieldPoint_map_continuous ℂ b).comp hr) h hh (fun x => liftedSection (E := E) (T := T) a s (r x)) (fun x => v x ^ d • q (r x))
    ((hv.pow d).smul (hq.comp hr)) u hu d ?_
  intro x hx
  rw [ha] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := right_ne_zero_of_mul hx
  obtain ⟨y, hy, hy'⟩ := liftedSection_spec (E := E) (T := T) a s (r x) h2
  have ht := he y (by rw [hy]; exact h2)
  rw [hy] at ht
  rw [hy', ht, ha, mul_pow, mul_inv_rev, ← mul_smul, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero d h1), mul_one]
end Q484.PositiveSection




