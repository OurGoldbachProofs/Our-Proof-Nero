import Q473Plus.Cad.LoopWitness
namespace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {G A L B : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra.IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A] [Group B]

theorem loop_detection (ρ : G →* Aˣ) (γ : G) (H : Subgroup G)
    (f : L →ₗ[ℚ] A) (act : L ≃ₗ⁅ℚ⁆ L) (ha : ∀ x, f (act x) = adjointMatrix ρ γ (f x))
    (b : B) (D : LieIdeal ℚ L) (hd : ∀ x, x ∈ D ↔ f x ∈ tangentCore ℚ_[p] ρ H)
    (u : B →* Equiv.Perm (retainedSum D)) (faithful : Function.Injective u)
    (compat : ∀ x, (u b x).val = act x.val)
    (a : ℕ) (ne : b ^ a ≠ 1) :
    ∃ x : L, adjointMatrix ρ (γ ^ a) (f x) - f x ∉ tangentCore ℚ_[p] ρ H := by
  by_contra! h
  have pow (m : ℕ) (x : L) : f (act^[m] x) = adjointMatrix ρ (γ ^ m) (f x) := by
    induction m with
    | zero => simp [adjointMatrix]
    | succ m ih => rw [Function.iterate_succ_apply',ha,ih,pow_succ']; simp [adjointMatrix,mul_assoc]
  have hi (m : ℕ) (x : retainedSum D) : (u (b ^ m) x).val = act^[m] x.val := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',map_mul,Equiv.Perm.mul_apply,compat,ih,Function.iterate_succ_apply']
  apply ne
  apply faithful
  rw [map_one]
  ext x
  rw [hi]
  apply sub_eq_zero.mp
  apply retained_disjoint (LieHom.id : L →ₗ⁅ℚ⁆ L) D (fun i : visibleFactors D => i.val)
    (fun i => i.property.1) (fun i => i.property.2) (ideal_center_zero (retainedSum D))
  · apply (retainedSum D).sub_mem _ x.property
    rw [← hi]
    exact (u (b^a) x).property
  · change act^[a] x.val - x.val ∈ D
    rw [hd,map_sub,pow]
    exact h _
end Q473Plus.Cad
