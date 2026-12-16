import Q484.Curve.StollTaylorDerivative
import Q484.Curve.StollDivisorOrders

namespace Q484.Curve
open Module
variable {k K : Type} [Field k] [CharZero k] [NontriviallyNormedField K]
    [CharZero K] [CompleteSpace K] [Algebra k K] {n : ℕ}

theorem stollTaylorPrimitive {G : Type} [AddCommGroup G] [Module k G]
    (φ : Module.Dual k (Fin n → k) →ₗ[k] G) (jet : G →ₗ[k] PowerSeries k)
    (g : K → Fin n → K) (hg : AnalyticAt K g 0) (zero : g 0 = 0)
    (eq : ∀ i j, localIntegralTaylor (fun t => deriv g t j) i =
      algebraMap k K (PowerSeries.coeff i (jet (φ (LinearMap.proj j))))) :
    localIntegralTaylor g = fun i j => algebraMap k K (stollSectionPrimitive φ jet i j) := by
  funext i j
  cases i with
  | zero => simp only [localIntegralTaylor_zero,zero,stollSectionPrimitive,Pi.zero_apply,map_zero]
  | succ i =>
    have h := (stollTaylorDerivative g hg i j).trans (eq i j)
    change ((i+1) • localIntegralTaylor g (i+1)) j = _ at h
    rw [← Nat.cast_smul_eq_nsmul K,Pi.smul_apply,smul_eq_mul] at h
    rw [stollSectionPrimitive,Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀,map_natCast,← h]
    exact (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)) _).symm

end Q484.Curve
