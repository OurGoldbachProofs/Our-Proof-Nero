import Q484.Mixed.ExpJet
import Q484.Mixed.ExpMonomial
import Q484.Mixed.ExpTail

namespace Q484.Mixed
open MvPolynomial NormedSpace
noncomputable section

variable {F L I T : Type} [Field F] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [Fintype I] [Fintype T]

def characterLayer (I : Type) [Fintype I] (j N : ℕ) (ζ : T → Fˣ)
    (a : T → ℤ) (h : ℕ) : MvPolynomial (I ⊕ T) F :=
  C (∏ i, (ζ i : F) ^ a i) * expLayer ((j : F) / (N : F)) (Sum.elim (fun _ => 0) a) h

theorem characterLayer_degree (j N : ℕ) (ζ : T → Fˣ) (a : T → ℤ) (h : ℕ) :
    (characterLayer I j N ζ a h).totalDegree ≤ h := by
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact expLayer_degree _ _ _

omit [CharZero L] [CompleteSpace L] [IsUltrametricDist L] in
theorem characterLayer_eval (σ : F →+* L) (v : I → L) (w : T → L) (j N : ℕ)
    (ζ : T → Fˣ) (a : T → ℤ) (h : ℕ) :
    eval (Sum.elim v w) (MvPolynomial.map σ (characterLayer I j N ζ a h)) =
      (∏ i, σ (ζ i : F) ^ a i) *
      ((((j : L) / (N : L)) * ∑ i, (a i : L) * w i) ^ h / (h.factorial : L)) := by
  let := σ.toAlgebra
  rw [characterLayer,map_mul,map_C,eval_mul,eval_C]
  rw [show σ = algebraMap F L from rfl, expLayer_eval]
  simp [Fintype.sum_sum_type]

set_option maxHeartbeats 800000 in
theorem characterLayer_series (σ : F →+* L) {p N : ℕ} (hp : p.Prime)
    (hsmall : ‖(p : L)‖ < 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrp : r ^ (p - 1) ≤ ‖(p : L)‖) (v : I → L) (w : T → L)
    (hw : ∀ i, ‖w i‖ ≤ r / 2) (a : T → ℤ) (hN : ¬ p ∣ N) (j : ℕ)
    (ζ : T → Fˣ) (hζ : ∀ i, (ζ i : F) ^ N = 1) :
    let φ := (eval (Sum.elim v w)).comp (MvPolynomial.map σ)
    HasSum (fun h => φ (characterLayer I j N ζ a h))
      (∏ i, (exp (((j : L) / (N : L)) * w i) * σ (ζ i : F)) ^ a i) ∧
    ∀ h : ℕ, ‖φ (characterLayer I j N ζ a h)‖ ≤ (1/2 : ℝ)^h := by
  intro φ
  obtain ⟨hbound,he⟩ := exp_monomial hp hsmall hr hr1 hrp w hw a hN j
  obtain ⟨hs,hb⟩ := exp_hasSum_half hp hsmall hr hr1 hrp hbound
  have nz : N ≠ 0 := fun e => hN (by rw [e]; exact dvd_zero p)
  have unit (i : T) : ‖σ (ζ i : F)‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one nz).mp
    rw [← norm_pow, ← map_pow, hζ, map_one, norm_one, one_pow]
  constructor
  · simp only [φ, RingHom.comp_apply, characterLayer_eval, mul_zpow, Finset.prod_mul_distrib,
      he]
    rw [mul_comm (exp _)]
    exact hs.mul_left _
  · intro h
    simp only [φ, RingHom.comp_apply, characterLayer_eval, norm_mul, norm_prod, norm_zpow,
      unit, one_zpow, Finset.prod_const_one, one_mul]
    exact hb h

end
end Q484.Mixed

