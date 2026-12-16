import Mathlib

namespace Q484.Curve
noncomputable section
variable {F E T σ : Type*} [Field F] [CharZero F] [Ring E] [Algebra ℚ E]
    [AddCommGroup T] [Module F T]
    (m n : ℕ) (a : σ → ℕ) (ρ : E →+* Module.End F T)
    (p : ∀ s, T →ₗ[F] Matrix (Fin n) (Fin (a s)) F)

/-- Rational endomorphisms acting by left multiplication on each unsaturated block. -/
def sigmaFieldSpace : Subalgebra ℚ E where
  carrier := {u | ∀ s, m*n < a s → ∃ c : Matrix (Fin n) (Fin n) F,
    ∀ x, p s (ρ u x) = c * p s x}
  zero_mem' := fun _ _ => ⟨0,fun _ => by simp⟩
  one_mem' := fun _ _ => ⟨1,fun _ => by simp⟩
  add_mem' := by
    intro u v hu hv s hs
    obtain ⟨c,hc⟩ := hu s hs
    obtain ⟨d,hd⟩ := hv s hs
    exact ⟨c+d,fun x => by rw [map_add,LinearMap.add_apply,map_add,hc,hd,Matrix.add_mul]⟩
  mul_mem' := by
    intro u v hu hv s hs
    obtain ⟨c,hc⟩ := hu s hs
    obtain ⟨d,hd⟩ := hv s hs
    exact ⟨c*d,fun x => by rw [map_mul,Module.End.mul_apply,hc,hd,Matrix.mul_assoc]⟩
  algebraMap_mem' := by
    intro q s _
    have eq : ρ.comp (algebraMap ℚ E) =
        (algebraMap F (Module.End F T)).comp (algebraMap ℚ F) := Subsingleton.elim _ _
    refine ⟨(algebraMap ℚ F q) • 1,fun x => ?_⟩
    have h := DFunLike.congr_fun eq q
    simp only [RingHom.comp_apply] at h
    rw [h,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,
      Module.End.one_apply,Matrix.smul_mul,Matrix.one_mul,map_smul]

theorem sigmaFieldSpace_mem (u : E) :
    u ∈ sigmaFieldSpace m n a ρ p ↔ ∀ s, m*n < a s →
      ∃ c : Matrix (Fin n) (Fin n) F, ∀ x, p s (ρ u x) = c * p s x := Iff.rfl

variable {D : Type*} [Ring D] [Algebra ℚ D] (inc : D →ₐ[ℚ] E)
    (W : D → σ → Matrix (Fin n) (Fin n) F)
    (compat : ∀ d s x, p s (ρ (inc d) x) = W d s * p s x)

include compat in
theorem sigmaFieldSpace_contains : inc.range ≤ sigmaFieldSpace m n a ρ p := by
  rintro _ ⟨d,rfl⟩
  exact fun s _ => ⟨W d s,compat d s⟩

def sigmaFieldSpaceInclusion (compat : ∀ d s x, p s (ρ (inc d) x) = W d s * p s x) :
    D →ₐ[ℚ] sigmaFieldSpace m n a ρ p :=
  inc.codRestrict _ fun d => sigmaFieldSpace_contains m n a ρ p inc W compat
    (show inc d ∈ inc.range from ⟨d,rfl⟩)

end
end Q484.Curve
