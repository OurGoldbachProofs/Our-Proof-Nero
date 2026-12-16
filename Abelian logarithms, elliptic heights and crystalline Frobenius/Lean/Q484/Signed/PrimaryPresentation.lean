import Q484.Signed.IntegralCharpoly

namespace Q484.Signed
open scoped TensorProduct

/-- The p-power blocks need no finite cardinality assumption. They vanish
on inverting p, while the integral characteristic generator keeps p^μ. -/
theorem primaryPresentation {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] (E : Module.End ℤ_[p] M) (μ : ℕ)
    (torsion : ∀ x : M, ∃ n : ℕ, p ^ n • x = 0) :
    IntegralPresentation (E.baseChange ℚ_[p]) (PowerSeries.C (p : ℤ_[p]) ^ μ) := by
  have hz (x : ℚ_[p] ⊗[ℤ_[p]] M) : x = 0 := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [hx, hy, add_zero]
    | tmul a m =>
      obtain ⟨n,hn⟩ := torsion m
      have hp : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
        exact_mod_cast pow_ne_zero n (Fact.out : p.Prime).ne_zero
      apply smul_right_injective _ hp
      dsimp only
      rw [smul_zero, Nat.cast_smul_eq_nsmul]
      change p ^ n • TensorProduct.mk ℤ_[p] ℚ_[p] M a m = 0
      rw [← map_nsmul, hn, map_zero]
  let _ : Subsingleton (ℚ_[p] ⊗[ℤ_[p]] M) := ⟨fun x y => (hz x).trans (hz y).symm⟩
  let b : Module.Basis (Fin 0) ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M) := Module.Basis.empty _
  refine ⟨Fin 0, inferInstance, inferInstance, b, 1, μ, ?_, ?_⟩
  · rw [show LinearMap.toMatrix b b (E.baseChange ℚ_[p]) = 0 by
      ext i; exact Fin.elim0 i]
    exact IntegralBlocks.empty
  · simp

end Q484.Signed
