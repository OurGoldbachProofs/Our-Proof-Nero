import Q484.Signed.CharacterTarget
import Q484.Signed.SelmerCoinvariants

namespace Q484.Signed
open Module
open scoped TensorProduct
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

theorem selmer_order_of_restriction {p : ℕ} [Fact p.Prime]
    {A V H B S : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup S]
    [Module ℤ_[p] (A →+ AddCircle (1 : ℚ))] [Module.Finite ℤ_[p] (A →+ AddCircle (1 : ℚ))]
    [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [Module ℤ_[p] (S →+ AddCircle (1 : ℚ))] [Module.Finite ℤ_[p] (S →+ AddCircle (1 : ℚ))]
    [AddCommGroup H] [Module ℚ_[p] H] [FiniteDimensional ℚ_[p] H]
    (T : V →ₗ[ℚ_[p]] V) (restrictionDual : (V ⧸ LinearMap.range T) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] (S →+ AddCircle (1 : ℚ))))
    (X : B →+ B) (res : S →+ X.ker) (hinj : Function.Injective res)
    (lift : ((B →+ AddCircle (1 : ℚ)) ⧸ (selmerDual (AddCircle (1 : ℚ)) X).range) →
      V ⧸ LinearMap.range T)
    (compare : ∀ c, restrictionDual (lift c) =
      (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (selmerDual (AddCircle (1 : ℚ)) res
        (selmerCoinvariants (AddCircle (1 : ℚ)) X c)))
    (i : (ℚ_[p] ⊗[ℤ_[p]] (A →+ AddCircle (1 : ℚ))) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] (S →+ AddCircle (1 : ℚ)))) (j : (ℚ_[p] ⊗[ℤ_[p]] (S →+ AddCircle (1 : ℚ))) →ₗ[ℚ_[p]] H) (hi : Function.Injective i)
    (hex : Function.Exact i j) (hj : Function.Surjective j)
    {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (blocks : Basis (Σ i, Fin (e i)) ℚ_[p] V)
    {r : ℕ} (points : Basis (Fin r) ℚ_[p] H)
    {ξ u : PowerSeries ℤ_[p]} (hu : PowerSeries.constantCoeff u ≠ 0)
    (hξ : ξ = (∏ i, PowerSeries.X ^ e i) * u) (ho : ξ.order = r) :
    Finite A ∧ Function.Bijective restrictionDual ∧
    Function.Bijective ((LinearMap.range T).mkQ.comp (LinearMap.ker T).subtype) := by
  have hs : Function.Surjective restrictionDual := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0,map_zero _⟩
    | tmul a χ =>
      obtain ⟨c,hc⟩ := selmerCoinvariants_surjective (AddCircle (1 : ℚ)) X res hinj χ
      change selmerDual (AddCircle (1 : ℚ)) res
        (selmerCoinvariants (AddCircle (1 : ℚ)) X c) = χ at hc
      refine ⟨a • lift c,?_⟩
      rw [map_smul, compare, hc, TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    | add x y hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a+b,map_add _ _ _⟩
  exact selmer_order_implies_sha_finite_characters T restrictionDual hs i j hi hex hj
    e blocks points hu hξ ho

end Q484.Signed
