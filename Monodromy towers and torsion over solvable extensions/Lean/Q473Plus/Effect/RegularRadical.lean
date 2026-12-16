import Q473Plus.Effect.TableDegree

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport MulOpposite
variable {R : Type*} [Ring R] {k : ℕ}

theorem trace_kernel (D : Coordinates (1 : R) k) (c : Fin k → ℤ)
    (ker : tableTrace (regularCoefficients D) *ᵥ c = 0) (y : R) :
    oppositeTrace D (op (D.decode c * y)) = 0 := by
  let t : R →+ ℤ :=
    { toFun := fun x => oppositeTrace D (op x)
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have basic (i : Fin k) : t (D.decode c * basisElement D i) = 0 := by
    rw [basis_sum,Finset.sum_mul]
    simp only [smul_mul_assoc,map_sum,map_zsmul]
    rw [tableTrace_eq] at ker
    refine Eq.trans ?_ (congrFun ker i)
    change (∑ l, c l • t (basisElement D l * basisElement D i)) =
      ∑ l, t (basisElement D l * basisElement D i) * c l
    exact Finset.sum_congr rfl fun l _ => by rw [zsmul_eq_mul,Int.cast_id,mul_comm]
  change t (D.decode c * y) = 0
  obtain ⟨v,rfl⟩ := basis_expansion D y
  rw [Finset.mul_sum]
  simp only [mul_smul_comm,map_sum,map_zsmul,basic,smul_zero,Finset.sum_const_zero]

/-- Bremner's trace-radical criterion applied to the opposite algebra, and
vanishing of the trace of a nilpotent operator on the given module. -/
theorem regular_nondegenerate (D : Coordinates (1 : R) k)
    (tr : R →+ ℤ) (adj : R → R)
    (positive : ∀ x, tr (x * adj x) = 0 → x = 0)
    (bremner : ∀ x, (∀ y, oppositeTrace D (op (x*y)) = 0) →
      ∀ y, IsNilpotent (x*y))
    (nil_trace : ∀ x, IsNilpotent x → tr x = 0) :
    (tableTrace (regularCoefficients D)).det ≠ 0 := by
  intro h
  obtain ⟨c,hc,ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hz := positive (D.decode c) (nil_trace _
    (bremner _ (trace_kernel D c ker) (adj (D.decode c))))
  apply hc
  rw [← D.roundtrip c,hz,map_zero]

end Q473Plus.Effect.RankTables

