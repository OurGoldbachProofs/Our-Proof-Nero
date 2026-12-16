import Q484.Curve.SigmaLargeTogether
import Q484.Curve.SigmaOrbitRigidity
import Q484.Curve.SigmaMaximum

namespace Q484.Curve
open Module
open scoped TensorProduct Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem sigmaUnequalDimension {F D E σ M G : Type*} [Field F] [CharZero F] [Algebra F ℂ]
    [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [Ring E] [Algebra ℚ E] [FiniteDimensional ℚ E] [Fintype σ] [Group G]
    [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] [Module E M]
    {n g m : ℕ} (a : σ → ℕ)
    (T : (Fin g → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
    (ρ : E →+* Module.End F (Fin g → F)) (inc : D →ₐ[ℚ] E)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (compat : ∀ t s x, simpleProjection a T s (ρ (inc t) x) =
      W ((1 : F) ⊗ₜ[ℚ] t) s * simpleProjection a T s x)
    (hg : g = ∑ s, n * a s) (hd : finrank ℚ D = Fintype.card σ * n ^ 2)
    (small : ∃ s, m*n < a s) (unequal : ¬∀ s t, a s = a t)
    (period : M →ₗ[ℚ] (Fin g → ℂ)) (span : Submodule.span ℂ (Set.range period) = ⊤)
    (nat : ∀ (u : E) x, period (u • x) =
      (LinearMap.toMatrix' (ρ u)).map (algebraMap F ℂ) *ᵥ period x)
    (hm : finrank ℚ M = 2*g)
    (act : G →* (E ≃ₐ[ℚ] E))
    (fixed : ∀ x, (∀ τ, act τ x = x) ↔ x ∈ inc.range)
    (fin : ∀ e, (Set.range fun τ => act τ e).Finite)
    (reg : ∀ u : E, u ≠ 0 → ∃ v, u * v ≠ 0 ∧ (u*v)*(u*v) = u*v)
    (transport : ∀ τ t, ∃ s, a s = a t ∧ ∀ u : E,
      (∀ x, simpleProjection a T s (ρ u x) = 0) →
        ∀ x, simpleProjection a T t (ρ (act τ u) x) = 0) :
    sigmaFieldSpace m n a ρ (simpleProjection a T) = inc.range := by
  have pos : 0 < finrank ℚ D := Module.finrank_pos
  haveI : NeZero n := ⟨by intro h; simp [hd,h] at pos⟩
  obtain ⟨t,_,ht,hmax⟩ := sigmaMaximum a hg hd pos small unequal
  let S := sigmaFieldSpace m n a ρ (simpleProjection a T)
  have incl : inc.range ≤ S := by
    rintro _ ⟨d,rfl⟩
    exact fun s _ => ⟨W ((1 : F) ⊗ₜ[ℚ] d) s,compat d s⟩
  let j := inc.codRestrict S fun d => incl (show inc d ∈ inc.range from ⟨d,rfl⟩)
  let I := {s // a s = a t}
  letI : Nonempty I := ⟨⟨t,rfl⟩⟩
  refine le_antisymm ?_ incl
  intro u hu
  obtain ⟨d,h⟩ := sigmaLargeTogether m n a T ρ j W compat period span nat hm
    (fun i : I => i.val) (fun i => by rw [i.property]; exact ht)
    (fun i => by rw [i.property]; exact hmax) ⟨u,hu⟩
  refine ⟨d,Eq.symm (sub_eq_zero.mp ?_)⟩
  apply sigmaOrbitRigidity a T ρ inc act fixed fin reg transport t (Nat.zero_lt_of_lt ht)
  intro s hs x
  rw [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero]
  exact h ⟨s,hs⟩ x

end Q484.Curve
