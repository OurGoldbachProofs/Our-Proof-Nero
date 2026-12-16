import Mathlib

namespace Q484.Mixed

/-- Lift a torsion tuple along the specified embedding, which need not
agree with the auxiliary embedding of the algebraic closure. -/
theorem receiving_torus {K D Ω L T : Type} [Field K] [Field D] [Field Ω] [Field L]
    [Algebra K D] [Algebra K Ω] [Algebra D Ω] [IsScalarTower K D Ω]
    [Algebra K L] [Algebra Ω L] [IsScalarTower K Ω L]
    [IsAlgClosed Ω] [CharZero Ω] [CharZero L] {N : ℕ} (hn : 0 < N)
    (avail : ∀ b : Ω, b ^ N = 1 → ∃ a : D, algebraMap D Ω a = b)
    (σ : D →ₐ[K] L) (y : Additive (T → Lˣ)) (hy : N • y = 0) :
    ∃ x : Additive (T → Dˣ), N • x = 0 ∧ ∀ i, σ (x.toMul i : D) = (y.toMul i : L) := by
  let : NeZero N := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω N
  obtain ⟨a, ha⟩ := avail ζ hζ.pow_eq_one
  have pa : IsPrimitiveRoot a N := by
    apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap D Ω) _ (algebraMap D Ω).injective
    rwa [ha]
  have ps : IsPrimitiveRoot (σ a) N := pa.map_of_injective σ.injective
  have hy' : y.toMul ^ N = 1 := congrArg Additive.toMul hy
  have lift (i : T) : ∃ u : Dˣ, u ^ N = 1 ∧ σ (u : D) = (y.toMul i : L) := by
    have h : (y.toMul i : L) ^ N = 1 := by
      rw [← Units.val_pow_eq_pow_val]
      exact congrArg (fun z : Lˣ => (z : L)) (congrFun hy' i)
    obtain ⟨j, _, hj⟩ := ps.eq_pow_of_pow_eq_one h
    have he : σ (a ^ j) = (y.toMul i : L) := (map_pow σ a j).trans hj
    have hnz : a ^ j ≠ 0 := by
      intro hz
      rw [hz, map_zero] at he
      exact (y.toMul i).ne_zero he.symm
    refine ⟨Units.mk0 (a ^ j) hnz, ?_, he⟩
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change (a ^ j) ^ N = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, pa.pow_eq_one, one_pow]
  choose u hu he using lift
  refine ⟨Additive.ofMul u, ?_, he⟩
  apply Additive.toMul.injective
  change u ^ N = 1
  funext i
  exact hu i

end Q484.Mixed
