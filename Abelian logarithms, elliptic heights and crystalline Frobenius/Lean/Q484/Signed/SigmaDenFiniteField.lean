import Q484.Signed.SigmaDenFinite
import Q484.Signed.SigmaLaurentDerivative
import Q484.Crystal.TraceCurveValuations

namespace Q484.Signed
open PowerSeries WeierstrassCurve.Affine Q484.Crystal

variable {K U : Type*} [Field K] [Field U] [Algebra K U]

theorem sigma_finite_derivative (F : U →ₐ[K] LaurentSeries K) (δ : U → U)
    (hd : ∀ z (j : ℤ), (F (δ z)).coeff (j-1) = (j : K) * (F z).coeff j)
    (x : U) (a : PowerSeries K) (ha : algebraMap (PowerSeries K) (LaurentSeries K) a = F x) :
    algebraMap (PowerSeries K) (LaurentSeries K) (derivative a) = F (δ x) := by
  have e := (sigma_laurent_deriv_iff 0 a (F x) (F (δ x)) (by simp [ha])).mp
    (fun i => by simpa only [add_sub_cancel_right] using hd x (i+1))
  have hn : algebraMap (PowerSeries K) (LaurentSeries K) X ≠ 0 :=
    fun h => PowerSeries.X_ne_zero (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
      (h.trans (map_zero _).symm))
  apply mul_left_cancel₀ hn
  simpa only [zero_add, pow_one, Nat.cast_zero, map_zero, zero_mul, sub_zero, map_mul] using e.symm

set_option maxHeartbeats 1500000 in
theorem sigma_den_finite_field [CharZero K] [DecidableEq K] {W : WeierstrassCurve.Affine K}
    (G : AddSubgroup W.Point) [Fintype G] [DecidablePred (· ∈ G)]
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (F : W.Point → U →ₐ[K] LaurentSeries K) (x y den : U) (δ : U → U)
    (l : K) (hl : l ≠ 0)
    (hc : ∀ i j : K, ∀ h : W.Nonsingular i j,
      traceExpansion (F (Point.some i j h) x) i ∧ traceExpansion (F (Point.some i j h) y) j)
    (dx : δ x = 2*y) (dy : δ y = 3*x^2 + 2*algebraMap K U W.a₂*x + algebraMap K U W.a₄)
    (hden : den = algebraMap K U l ^ 2 * ∏ T ∈ (Finset.univ : Finset G).erase 0,
      (x - algebraMap K U (sigmaPointX (T : W.Point))))
    (P : W.Point) (hP : P ≠ 0)
    (hd : ∀ z (j : ℤ), (F P (δ z)).coeff (j-1) = (j : K) * (F P z).coeff j) :
    ∃ u : PowerSeries K, constantCoeff u ≠ 0 ∧ F P den =
      algebraMap (PowerSeries K) (LaurentSeries K) (X^(2*(if P ∈ G then 1 else 0) : ℕ)*u) := by
  cases P with
  | zero => exact (hP rfl).elim
  | some i j h =>
    obtain ⟨⟨a,ha,ha₀⟩,⟨b,hb,hb₀⟩⟩ := hc i j h
    have hC (c : K) : algebraMap (PowerSeries K) (LaurentSeries K) (C c) =
        algebraMap K (LaurentSeries K) c := by
      change ((C c : PowerSeries K) : LaurentSeries K) = _
      ext n
      rw [PowerSeries.coeff_coe, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
      by_cases hn : n = 0
      · subst n
        simp
      · rw [HahnSeries.coeff_single_of_ne (by omega)]
        split_ifs
        · rfl
        · simp [PowerSeries.coeff_C, hn]
    have da : derivative a = 2*b := by
      apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
      rw [sigma_finite_derivative _ δ hd x a ha,dx]
      simp only [map_mul,map_ofNat,hb]
    have db : derivative b = 3*a^2 + 2*C W.a₂*a + C W.a₄ := by
      apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
      rw [sigma_finite_derivative _ δ hd y b hb,dy]
      simp only [map_add,map_mul,map_pow,map_ofNat,AlgHom.commutes,hC,ha]
    obtain ⟨u,hu,he⟩ := sigma_den_finite G h1 h3 h a b ha₀ hb₀ da db l hl
    refine ⟨u,hu,?_⟩
    rw [hden,← he]
    simp only [map_mul,map_pow,map_prod,map_sub,AlgHom.commutes,ha,hC]

end Q484.Signed
