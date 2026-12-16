import Q484.Curve.HodgeFaithfulBound
import Q484.Curve.SigmaBalancedSpan
import Q484.Curve.SigmaCoefficientDimension

namespace Q484.Curve
open Module
open scoped TensorProduct Matrix

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 200000

theorem sigmaSubalgebraDimension {F D E M : Type*} [Field F] [CharZero F] [Algebra F ℂ]
    [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [Ring E] [Nontrivial E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] [Module E M] [IsScalarTower ℚ E M]
    {d : ℕ} (S : Subalgebra ℚ E)
    (ρ : E →+* Module.End F (Fin d → F)) (inc : D →ₐ[ℚ] E)
    (below : inc.range ≤ S)
    (inside : ∀ u : S, ρ u.val ∈ Submodule.span F (Set.range fun t => ρ (inc t)))
    (H : Module.End ℂ (ℂ ⊗[ℚ] M))
    (swap : ∀ x, hodgeConjugation M (H x) = (1-H) (hodgeConjugation M x))
    (period : (ℂ ⊗[ℚ] M) →ₗ[ℂ] (Fin d → ℂ))
    (detect : ∀ x y, period x = period y → H x = H y)
    (natural : ∀ (u : E) (x : M), period ((1 : ℂ) ⊗ₜ[ℚ] (u • x)) =
      (LinearMap.toMatrix' (ρ u)).map (algebraMap F ℂ) *ᵥ period ((1 : ℂ) ⊗ₜ[ℚ] x))
    (faith : ∀ u v : E, (∀ x : M, u • x = v • x) → u = v) :
    S = inc.range ∨ finrank ℚ S.toSubmodule = 2 * finrank ℚ D := by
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
  have bound : finrank ℚ S.toSubmodule ≤ 2 * finrank ℚ D :=
    hodge_span_bound (R := ↥S) (B := D) (M := M) der S.val.toLinearMap inc.toLinearMap span H swap period detect
      (fun r => natural r.val) (fun t => natural (inc t))
      (fun u v h => Subtype.ext (faith u.val v.val h))
  obtain ⟨r,hr,dim,eq⟩ := sigmaCoefficientDimension inc S below
  rw [dim] at bound
  have le : r ≤ 2 := Nat.le_of_mul_le_mul_right bound Module.finrank_pos
  rcases (show r = 1 ∨ r = 2 by omega) with h|h
  · exact Or.inl (eq.mp h)
  · exact Or.inr (by change finrank ℚ S.toSubmodule = _; rw [dim,h])

end Q484.Curve


