import Q484.Quant.DiscOverhead
import Q484.Quant.DiscEmbedding
import Q484.Criterion.PathExpansion

namespace Q484.Quant
open Q484.Criterion Q484.Tensor Q484.Scales Filter

theorem disc_degree_bound {U b t : ℕ} (hu : 8 ≤ U) (hb : b ≤ U) (ht : t ≤ U^100) :
    1 + t * (2 + 2*b) ≤ U^110 := by
  have h1 : 1 ≤ U := by omega
  have hx : 2 + 2*b ≤ U^2 := by nlinarith
  have hy := Nat.mul_le_mul ht hx
  rw [← pow_add] at hy
  have hz : 1 ≤ U^(100+2) := one_le_pow₀ h1
  calc
    _ ≤ U^(100+2) * 2 := by omega
    _ ≤ U^(100+2) * U := Nat.mul_le_mul_left _ (by omega)
    _ = U^(100+2+1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right h1 (by decide)

theorem disc_path_card {I J : Type} [Fintype I] [Fintype J] {U b : ℕ}
    (hu : 8 ≤ U) (hb : b ≤ U) (hi : Fintype.card I + Fintype.card J ≤ 2^(2*U)) :
    Fintype.card (StationPath b I (I ⊕ J)) ≤ 2^(U^3) := by
  simp only [StationPath, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_sum]
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_trans (Nat.le_add_right _ _) hi) (b+1))
    (Nat.pow_le_pow_left hi b)
  rw [← pow_mul, ← pow_mul, ← pow_add] at h
  apply h.trans
  apply Nat.pow_le_pow_right (by decide)
  have hw : 2*(b+1) + 2*b ≤ U^2 := by nlinarith
  refine le_trans ?_ (Nat.mul_le_mul_left U hw |>.trans_eq (pow_succ' U 2).symm)
  exact le_of_eq (by ring)

theorem disc_card_tail {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    {U b t width : ℕ} (hu : 8 ≤ U) (hb : b ≤ U) (ht : t ≤ U^100)
    (hw : width ≤ 2^U) (hi : Fintype.card I + Fintype.card J ≤ 2^(2*U))
    (hc : Fintype.card T ≤ 2^U) :
    Real.sqrt (Fintype.card (StationStreams b width t)) ≤ (2 : ℝ)^(U^110) ∧
    (Fintype.card T : ℝ) * (Fintype.card (StationPath b I (I ⊕ J)) : ℝ)^t ≤
      (2 : ℝ)^(U^110) ∧
    1 + t * (2 + 2*b) ≤ U^110 := by
  have h1 : 1 ≤ U := by omega
  refine ⟨?_, ?_, disc_degree_bound hu hb ht⟩
  · have hs : 3*b + 2*U ≤ U^2 := by nlinarith
    have h := disc_stream_size (t := t) (bits := b) (W := ((U^2 : ℕ) : ℝ))
      hw (by exact_mod_cast hs)
    rw [← Nat.cast_mul, Real.rpow_natCast] at h
    apply h.trans
    apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    refine (Nat.mul_le_mul_right _ ht).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right h1 (by decide)
  · have h := Nat.mul_le_mul hc (Nat.pow_le_pow_left (disc_path_card hu hb hi) t)
    rw [← pow_mul, ← pow_add] at h
    have hx : U^3*t ≤ U^(3+100) := by rw [pow_add]; exact Nat.mul_le_mul_left _ ht
    have hy : U ≤ U^(3+100) := Nat.le_self_pow (by decide) _
    have hz : U + U^3*t ≤ U^110 := by
      calc
        _ ≤ U^(3+100)*2 := by omega
        _ ≤ U^(3+100)*U := Nat.mul_le_mul_left _ (by omega)
        _ = U^(3+100+1) := (pow_succ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right h1 (by decide)
    exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide) hz)

end Q484.Quant
