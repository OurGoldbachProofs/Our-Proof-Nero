import Q484.Curve.Saturation

namespace Q484.Curve

open Module

/-- The two conjugate columns already bound the degree of the
coefficient ring. No independent upper bound for its dimension is needed. -/
theorem columns_degree_bound {d e g n a b : ℕ}
    (hg : 0 < g) (hn : 0 < n)
    (hp : (a+b)*d = 2*g*n) (ha : a*e ≤ 2*g*n) (hb : b*e ≤ 2*g*n) :
    e ≤ d+d := by
  have hpos : 0 < a+b := by
    by_contra! h
    have hz : a+b = 0 := by omega
    rw [hz, zero_mul] at hp
    have : 0 < 2*g*n := by positivity
    omega
  by_contra! h
  have hlt := Nat.mul_lt_mul_of_pos_left h hpos
  rw [mul_add, hp, add_mul a b e] at hlt
  omega

/-- The map ev evaluates m geometric coefficients at the given points.
Each column is embedded in the multiplicity space on rational homology
after scalar extension. -/
theorem saturation_from_columns
    {A W K V : Type*} [AddCommGroup A] [AddCommGroup W] [Module ℚ W]
    [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (Γ : AddSubgroup A) (L : A →+ V) (ι : A →+ W)
    (hker : ∀ x, ι x = 0 → ∃ t : ℕ, 0 < t ∧ t • x = 0)
    {R D M : Type*} [DivisionRing R] [DivisionRing D]
    [Algebra ℚ R] [FiniteDimensional ℚ R]
    [AddCommGroup M] [Module R M] [Module D M] [FiniteDimensional R M]
    [Module ℚ M] [IsScalarTower ℚ R M] [FiniteDimensional ℚ M]
    {m d g n : ℕ}
    (hr : finrank ℚ (Submodule.span ℚ (ι '' (Γ : Set A))) = m*d)
    (ev : (Fin m → R) →ₗ[ℚ] W)
    (hrep : ∀ x ∈ logPreimage Γ L K, ∃ f, ev f = ι x)
    (hd : 0 < d) (hm : d ∣ finrank ℚ R)
    (hsmall : m*d < g) (hsize : finrank ℚ M = 2*g)
    {I : Type*} [Nonempty I] (a : I → ℕ) (c : I → I)
    (hn : 0 < n) (hp : ∀ i, (a i + a (c i))*d = 2*g*n)
    (col : ∀ i, (Fin (a i) → ℂ) →ₗ[ℂ] (Fin (n * finrank R M) → ℂ))
    (hinj : ∀ i, Function.Injective (col i))
    (hgeom : (∀ i, a i * d = g*n) → finrank ℚ R = 2*d →
      ∀ P : M →ₗ[R] M, ∃ r : D, ∀ z, P z = r • z) :
    logPreimage Γ L K = divisionSet Γ := by
  have inc : Submodule.span ℚ (ι '' logPreimage Γ L K) ≤ LinearMap.range ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact hrep x hx
  have := FiniteDimensional.of_injective _ (Submodule.inclusion_injective inc)
  have hu := (Submodule.finrank_mono inc).trans (LinearMap.finrank_range_le ev)
  rw [Module.finrank_pi_fintype] at hu
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hu
  have hdim : finrank ℚ R * finrank R M = 2*g := by
    rw [Module.finrank_mul_finrank ℚ R M, hsize]
  have hcol (i : I) : a i * finrank ℚ R ≤ 2*g*n := by
    have h := LinearMap.finrank_le_finrank_of_injective (hinj i)
    simp only [Module.finrank_pi, Fintype.card_fin] at h
    apply (Nat.mul_le_mul_right (finrank ℚ R) h).trans
    rw [mul_assoc, Nat.mul_comm (finrank R M), hdim, Nat.mul_comm n]
  obtain ⟨i⟩ := ‹Nonempty I›
  have hf := columns_degree_bound (by omega : 0 < g) hn (hp i) (hcol i) (hcol (c i))
  exact saturation_simple_blocks Γ L ι hker hr hu hd
    (Nat.le_of_dvd Module.finrank_pos hm) hm hf a c hp hcol hsmall hdim hgeom

end Q484.Curve
