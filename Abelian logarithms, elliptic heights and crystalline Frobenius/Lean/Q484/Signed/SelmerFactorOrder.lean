import Q484.Signed.SelmerKummerOrder
import Q484.Signed.LocalFactors

namespace Q484.Signed
open Module
open scoped TensorProduct
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

/- The elementary divisors give both the localized module with its X-action
and its characteristic ideal. The generators are compared after clearing
two denominators outside (X). -/
set_option maxHeartbeats 800000 in
theorem selmer_order_of_local_factors {p : ℕ} [Fact p.Prime]
    {A C S B : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup S]
    [AddCommGroup B] 
    [Module ℤ_[p] (KummerChar A)]
    [Module ℤ_[p] (KummerChar C)] [Module.Finite ℤ_[p] (KummerChar C)]
    [Module ℤ_[p] (KummerChar S)] [Module.Finite ℤ_[p] (KummerChar S)]
    (X : B →+ B) [Module ℤ_[p] (dualCoinv X)]
    (res : S →+ X.ker) (hinj : Function.Injective res)
    {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (base : (localFactors ℚ_[p] e ⧸ LinearMap.range (localFactorX ℚ_[p] e)) ≃ₗ[ℚ_[p]]
      (ℚ_[p] ⊗[ℤ_[p]] dualCoinv X))
    (f : C →+ S) (g : S →+ A) (hf : Function.Injective f)
    (hex : Function.Exact f g) (hg : Function.Surjective g)
    {r : ℕ} (points : Basis (Fin r) ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] KummerChar C))
    {ξ a b : PowerSeries ℤ_[p]} (ha : PowerSeries.constantCoeff a ≠ 0)
    (hb : PowerSeries.constantCoeff b ≠ 0)
    (hξ : a * ξ = (∏ i, PowerSeries.X ^ e i) * b) (ho : ξ.order = r) :
    Finite A ∧ localFactorX ℚ_[p] e = 0 ∧ (∀ i, e i ≤ 1) := by
  classical
  letI : FiniteDimensional ℚ_[p] (localFactors ℚ_[p] e) :=
    Module.Finite.of_basis (localFactorBasis ℚ_[p] e)
  have hz : a.order = 0 := by
    by_contra hn
    exact ha (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hn)
  have horder : (a * ξ).order = r := by
    rw [PowerSeries.order_mul, hz, zero_add, ho]
  obtain ⟨hA,hT,_⟩ := selmer_order_of_kummer X res hinj (localFactorX ℚ_[p] e)
    (localFactorX_nilpotent ℚ_[p] e) base f g hf hex hg e (localFactorBasis ℚ_[p] e)
    points hb hξ horder
  refine ⟨hA,hT,signed_blocks_le_one e (localFactorBasis ℚ_[p] e) _ hT ?_⟩
  intro i j hj
  exact localFactorX_basis ℚ_[p] e i ⟨j,by omega⟩ hj

end Q484.Signed

