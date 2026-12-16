import Q484.Crystal.TraceTransportContract
import Q484.Crystal.TraceTransportCoeff
import Q484.Crystal.TraceTransportFixed

namespace Q484.Crystal
open MvPowerSeries
variable {σ K n : Type*} [CommRing K] [Fintype n]

theorem trace_transport_defect_of_constant (q : ℕ) (hq : 1 < q)
    (φ : MvPowerSeries σ K →+* MvPowerSeries σ K)
    (hφ : ∀ f d, coeff d (φ f) = 0 ∨ ∃ a, q • a = d ∧ coeff d (φ f) = coeff a f)
    (s : MvPowerSeries σ K) (hs : constantCoeff s = 0)
    (U R F : Matrix n n (MvPowerSeries σ K))
    (eq : R = s • (U * R.map φ * F)) : R = 0 := by
  have he : R = (s • U) * R.map φ * F := by
    rw [Matrix.smul_mul,Matrix.smul_mul]
    exact eq
  apply Matrix.ext
  intro i j
  ext d
  rw [Matrix.zero_apply,map_zero]
  generalize hd : d.degree = m
  induction m using Nat.strong_induction_on generalizing i j d with
  | ind m ih =>
    by_cases hm : m = 0
    · have hz := trace_transport_degree_zero (hd.trans hm)
      subst d
      rw [eq,Matrix.smul_apply,smul_eq_mul,coeff_zero_eq_constantCoeff_apply,
        map_mul,hs,zero_mul]
    · have low : ∀ i j (a : σ →₀ ℕ), a.degree < m → coeff a (R i j) = 0 :=
        fun i j a ha => ih a.degree ha i j a rfl
      have hz := trace_transport_contract_zero q hq φ hφ (s • U) R F m
        (Nat.pos_of_ne_zero hm) low i j d hd.le
      rw [← he] at hz
      exact hz

theorem trace_transport_defect (q : ℕ) (hq : 1 < q) (i : σ)
    (U R F : Matrix n n (MvPowerSeries σ K))
    (eq : R = ((q : MvPowerSeries σ K) * (X i : MvPowerSeries σ K)^(q-1)) •
      (U * R.map (expand (σ := σ) (R := K) q (by omega)) * F)) : R = 0 := by
  have hn : q ≠ 0 := by omega
  refine trace_transport_defect_of_constant q hq (expand (σ := σ) (R := K) q hn).toRingHom
    (trace_transport_coeff q hn)
    ((q : MvPowerSeries σ K) * (X i : MvPowerSeries σ K)^(q-1)) ?_ U R F eq
  rw [map_mul,map_pow,constantCoeff_X,zero_pow (show q-1 ≠ 0 by omega),mul_zero]

end Q484.Crystal
