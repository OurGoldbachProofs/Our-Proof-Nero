import Q484.Curve.SigmaProjector
import Q484.Curve.SigmaSubDivision
import Q484.Curve.SigmaPeriod
import Q484.Curve.HodgeFaithfulBound
import Q484.Curve.SigmaBalancedSpan
import Q484.Curve.SigmaCoefficientDimension

namespace Q484.Curve
open Module
open scoped TensorProduct Matrix ComplexConjugate

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

theorem sigmaExcludeDouble {F D E M : Type*} [Field F] [CharZero F] [Algebra F ℂ]
    [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [Ring E] [Nontrivial E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] [Module E M] [IsScalarTower ℚ E M]
    {d : ℕ} (S : Subalgebra ℚ E)
    (ρ : E →+* Module.End F (Fin d → F)) (inc : D →ₐ[ℚ] E)

    (inside : ∀ u : S, ρ u.val ∈ Submodule.span F (Set.range fun t => ρ (inc t)))
    (period : M →ₗ[ℚ] (Fin d → ℂ))
    (e : (ℂ ⊗[ℚ] M) ≃ₗ[ℂ] ((Fin d → ℂ) × (Fin d → ℂ)))
    (he : ∀ x : M, e ((1 : ℂ) ⊗ₜ[ℚ] x) = (period x, fun i => conj (period x i)))
    (nat : ∀ (u : E) x, period (u • x) =
      (LinearMap.toMatrix' (ρ u)).map (algebraMap F ℂ) *ᵥ period x)

    (units : ∀ u : E, u ≠ 0 → IsUnit u)
    {J : Type*} [Fintype J] (b : J → M)
    (Λ : AddSubgroup M) (gen : AddSubgroup.closure (Set.range b) = Λ)
    (hΛ : Submodule.span ℚ (Λ : Set M) = ⊤)
    (chow : ∀ f : Module.End ℂ (Fin d → ℂ),
      (∀ x ∈ Λ, ∃ y ∈ Λ, f (period x) = period y) →
      ∃ u : E, ∀ x : M, f (period x) = period (u • x))
    (small : finrank ℚ D < d) (dim : finrank ℚ S.toSubmodule = 2 * finrank ℚ D) :
    False := by
  have hm : finrank ℚ M = 2*d := by
    have h := e.finrank_eq
    rw [Module.finrank_baseChange,Module.finrank_prod] at h
    simpa [two_mul] using h
  haveI : Nontrivial M := by
    by_contra h
    letI : Subsingleton M := not_nontrivial_iff_subsingleton.mp h
    have hz : finrank ℚ M = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨_,H,P,pure,swap,onto,fiber,natural⟩ := sigmaPeriod period e he ρ nat
  letI : DivisionRing S := sigmaSubDivision S units
  letI : Module S M := Module.compHom M S.val.toRingHom
  letI : IsScalarTower ℚ S M := by
    constructor
    intro r t x
    change (r • t.val) • x = r • (t.val • x)
    rw [smul_assoc]
  letI : Module D M := Module.compHom M inc.toRingHom
  letI : IsScalarTower ℚ D M := by
    constructor
    intro r t x
    change inc (r • t) • x = r • (inc t • x)
    rw [map_smul,smul_assoc]
  let der := fun u : E => LinearMap.toMatrix' (ρ u)
  have span (r : S) : der r.val ∈ Submodule.span F (Set.range fun t => der (inc t)) := by
    have hr := inside r
    unfold der
    generalize ρ r.val = f at hr ⊢
    induction hr using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t,rfl⟩ := hx
      exact Submodule.subset_span ⟨t,rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have projector := sigmaProjectorOfSpan (R := ↥S) (B := D) (M := M) der S.val.toLinearMap
    inc.toLinearMap span H swap P (fun x y => (fiber x y).mp)
    (fun r => natural r.val) (fun t => natural (inc t)) dim
  refine sigmaNoProjector units H projector ?_ ?_
  · apply hodge_lattice_realize b Λ gen hΛ P onto H fiber swap
    simpa only [pure] using chow
  · change finrank ℚ S.toSubmodule < finrank ℚ M
    omega

end Q484.Curve
