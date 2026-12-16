import Mathlib

namespace Q484.Crystal
open MvPowerSeries
variable {σ K n : Type*} [CommRing K] [Fintype n]
set_option maxHeartbeats 1200000

private theorem trace_transport_mul_zero (A B : Matrix n n (MvPowerSeries σ K))
    (m : ℕ) (hz : (∀ i j (a : σ →₀ ℕ), a.degree ≤ m → coeff a (A i j) = 0) ∨
      (∀ i j (b : σ →₀ ℕ), b.degree ≤ m → coeff b (B i j) = 0))
    (i j : n) (d : σ →₀ ℕ) (hd : d.degree ≤ m) : coeff d ((A*B) i j) = 0 := by
  classical
  rw [Matrix.mul_apply,map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have h : p.1.degree + p.2.degree ≤ m := by
    rw [← map_add,Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    exact hd
  rcases hz with hl | hr
  · rw [hl i k p.1 (by omega),zero_mul]
  · rw [hr k j p.2 (by omega),mul_zero]

theorem trace_transport_contract_zero (q : ℕ) (hq : 1 < q)
    (φ : MvPowerSeries σ K →+* MvPowerSeries σ K)
    (hφ : ∀ f d, coeff d (φ f) = 0 ∨ ∃ a, q • a = d ∧ coeff d (φ f) = coeff a f)
    (U R F : Matrix n n (MvPowerSeries σ K)) (m : ℕ) (hm : 0 < m)
    (hR : ∀ i j (d : σ →₀ ℕ), d.degree < m → coeff d (R i j) = 0)
    (i j : n) (d : σ →₀ ℕ) (hd : d.degree ≤ m) :
    coeff d ((U * R.map φ * F) i j) = 0 := by
  apply trace_transport_mul_zero _ _ m (Or.inl ?_) i j d hd
  apply trace_transport_mul_zero _ _ m (Or.inr ?_)
  intro k l b hb
  change coeff b (φ (R k l)) = 0
  rcases hφ (R k l) b with hz | ⟨a,ha,he⟩
  · exact hz
  rw [he]
  apply hR
  rw [← ha,map_nsmul,smul_eq_mul] at hb
  by_contra! hge
  have hlt := Nat.mul_lt_mul_of_pos_right hq hm
  rw [one_mul] at hlt
  exact hlt.not_ge ((Nat.mul_le_mul_left q hge).trans hb)

theorem trace_transport_contract (q : ℕ) (hq : 1 < q)
    (φ : MvPowerSeries σ K →+* MvPowerSeries σ K)
    (hφ : ∀ f d, coeff d (φ f) = 0 ∨ ∃ a, q • a = d ∧ coeff d (φ f) = coeff a f)
    (U F : Matrix n n (MvPowerSeries σ K))
    (R S : Matrix n n (MvPowerSeries σ K)) (m : ℕ) (hm : 0 < m)
    (h : ∀ d : σ →₀ ℕ, d.degree < m → ∀ i j, coeff d (R i j) = coeff d (S i j))
    (d : σ →₀ ℕ) (hd : d.degree = m) (i j : n) :
    coeff d ((U * R.map φ * F) i j) = coeff d ((U * S.map φ * F) i j) := by
  have hz : ∀ k l (a : σ →₀ ℕ), a.degree < m → coeff a ((R-S) k l) = 0 := by
    intro k l a ha
    rw [Matrix.sub_apply,map_sub,h a ha,sub_self]
  have e : (R-S).map φ = R.map φ - S.map φ := by
    ext k l : 1
    exact map_sub φ _ _
  have he := trace_transport_contract_zero q hq φ hφ U (R-S) F m hm hz i j d hd.le
  rw [e,mul_sub,sub_mul,Matrix.sub_apply,map_sub] at he
  exact sub_eq_zero.mp he

end Q484.Crystal
