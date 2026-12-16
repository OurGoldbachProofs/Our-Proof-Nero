import Q484.Signed.LocalLength
import Q484.Signed.SelmerKummer
import Q484.Signed.ShaFinite
import Q484.Signed.SelmerFinite

namespace Q484.Signed
open Module
open scoped TensorProduct

theorem selmer_order_implies_sha_finite {p : ℕ} [Fact p.Prime]
    {A D C V W H : Type*} [AddCommGroup A] [AddCommGroup D]
    [AddCommGroup C] [Module ℤ_[p] C] [Module.Finite ℤ_[p] C]
    [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [AddCommGroup W] [Module ℚ_[p] W] [FiniteDimensional ℚ_[p] W]
    [AddCommGroup H] [Module ℚ_[p] H] [FiniteDimensional ℚ_[p] H]
    (T : V →ₗ[ℚ_[p]] V) (restrictionDual : (V ⧸ LinearMap.range T) →ₗ[ℚ_[p]] W)
    (hs : Function.Surjective restrictionDual)
    (i : (ℚ_[p] ⊗[ℤ_[p]] C) →ₗ[ℚ_[p]] W) (j : W →ₗ[ℚ_[p]] H) (hi : Function.Injective i)
    (hex : Function.Exact i j) (hj : Function.Surjective j)
    {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (blocks : Basis (Σ i, Fin (e i)) ℚ_[p] V)
    {r : ℕ} (points : Basis (Fin r) ℚ_[p] H)
    {ξ u : PowerSeries ℤ_[p]} (hu : PowerSeries.constantCoeff u ≠ 0)
    (hξ : ξ = (∏ i, PowerSeries.X ^ e i) * u) (ho : ξ.order = r)
    (pair : C →+ A →+ D)
    (sep : ∀ a b : A, (∀ χ, pair χ a = pair χ b) → a = b)
    (torsion : ∀ n : ℕ, n ≠ 0 → Finite {d : D // n • d = 0}) :
    Finite A ∧ Function.Bijective restrictionDual ∧
    Function.Bijective ((LinearMap.range T).mkQ.comp (LinearMap.ker T).subtype) := by
  have horder := signed_elementary_length e blocks points hu hξ ho
  obtain ⟨h,hr,ht⟩ := selmer_kummer_equality T restrictionDual hs i j hi hex hj horder
  letI : Finite C := shaFiniteOfRationalization h
  exact ⟨finite_of_finite_dual pair sep torsion, hr, ht⟩

end Q484.Signed
