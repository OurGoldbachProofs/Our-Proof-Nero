import Q484.Signed.SelmerConverse

namespace Q484.Signed
open Module
open scoped TensorProduct

noncomputable def characterTargetDivisible : DivisibleBy (AddCircle (1 : ℚ)) ℤ := by
  let _ : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
  infer_instance

theorem characterTargetFinite (n : ℕ) (hn : n ≠ 0) :
    Finite {d : AddCircle (1 : ℚ) // n • d = 0} :=
  (AddCircle.finite_torsion (1 : ℚ) (Nat.pos_of_ne_zero hn)).to_subtype

/-- All abelian groups, in particular p-primary groups, are separated by
their characters with values in the rational circle. -/
theorem characterTargetSeparates {A : Type*} [AddCommGroup A] (a b : A)
    (h : ∀ χ : A →+ AddCircle (1 : ℚ), χ a = χ b) : a = b := by
  apply sub_eq_zero.mp
  apply CharacterModule.eq_zero_of_character_apply
  intro χ
  rw [map_sub, sub_eq_zero]
  exact h χ

theorem selmer_order_implies_sha_finite_characters {p : ℕ} [Fact p.Prime]
    {A V W H : Type*} [AddCommGroup A]
    [Module ℤ_[p] (A →+ AddCircle (1 : ℚ))] [Module.Finite ℤ_[p] (A →+ AddCircle (1 : ℚ))]
    [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [AddCommGroup W] [Module ℚ_[p] W] [FiniteDimensional ℚ_[p] W]
    [AddCommGroup H] [Module ℚ_[p] H] [FiniteDimensional ℚ_[p] H]
    (T : V →ₗ[ℚ_[p]] V) (restrictionDual : (V ⧸ LinearMap.range T) →ₗ[ℚ_[p]] W)
    (hs : Function.Surjective restrictionDual)
    (i : (ℚ_[p] ⊗[ℤ_[p]] (A →+ AddCircle (1 : ℚ))) →ₗ[ℚ_[p]] W) (j : W →ₗ[ℚ_[p]] H) (hi : Function.Injective i)
    (hex : Function.Exact i j) (hj : Function.Surjective j)
    {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (blocks : Basis (Σ i, Fin (e i)) ℚ_[p] V)
    {r : ℕ} (points : Basis (Fin r) ℚ_[p] H)
    {ξ u : PowerSeries ℤ_[p]} (hu : PowerSeries.constantCoeff u ≠ 0)
    (hξ : ξ = (∏ i, PowerSeries.X ^ e i) * u) (ho : ξ.order = r) :
    Finite A ∧ Function.Bijective restrictionDual ∧
    Function.Bijective ((LinearMap.range T).mkQ.comp (LinearMap.ker T).subtype) :=
  selmer_order_implies_sha_finite T restrictionDual hs i j hi hex hj e blocks points
    hu hξ ho (AddMonoidHom.id _) characterTargetSeparates characterTargetFinite

end Q484.Signed
