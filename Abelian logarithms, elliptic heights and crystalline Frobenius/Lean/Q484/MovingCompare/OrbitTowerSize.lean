import Q484.MovingCompare.OrbitDirection

namespace Q484.MovingCompare

set_option maxHeartbeats 900000 in
theorem orbit_tower_size {m : ℕ} {R z C p δ : ℝ}
    (hm : 1 ≤ m) (hr : 4 ≤ R) (hz : 0 ≤ z)
    (hC : 3*z+4 ≤ C) (hp : 16*((m:ℝ)*R^C) ≤ p)
    (hd : δ ≤ 2*(2:ℝ)^(-2*p)) :
    let budget := (m:ℝ)*R^C
    let B := (2:ℝ)^((m:ℝ)*R^(2*(z+1)+1))
    let block := (2:ℝ)^((m:ℝ)*R^(3*z+1))
    let tol := (2:ℝ)^(-(7/4:ℝ)*p)/2
    0 ≤ tol ∧ (2:ℝ)^((m:ℝ)*R^(2*z+2))*δ ≤ tol ∧
    1 ≤ B ∧ 0 ≤ block ∧ block ≤ 2^budget ∧
    B+(tol+tol) ≤ 2^budget ∧ tol+tol ≤ (2:ℝ)^(-(7/4:ℝ)*p) := by
  intro budget B block tol
  have hr₁ : 1 ≤ R := by linarith
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hbase : 1 ≤ (m:ℝ)*R^(2*(z+1)+1) :=
    one_le_mul_of_one_le_of_one_le hm₁ (Real.one_le_rpow hr₁ (by linarith))
  have hmono {x y : ℝ} (hxy : x ≤ y) : (m:ℝ)*R^x ≤ (m:ℝ)*R^y :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ hxy) (Nat.cast_nonneg _)
  have hbig : (m:ℝ)*R^(2*(z+1)+1)+1 ≤ budget := by
    have h := hmono (show 2*(z+1)+1+1 ≤ C by linarith)
    rw [Real.rpow_add (by linarith : 0 < R),Real.rpow_one,← mul_assoc] at h
    unfold budget
    linarith only [h,hbase,mul_le_mul_of_nonneg_left hr (zero_le_one.trans hbase)]
  change 16*budget ≤ p at hp
  have hp₀ : 0 ≤ p := by linarith only [hp,hbig,hbase]
  obtain ⟨h₁,h₂,h₃⟩ := orbit_direction hd
    (show (m:ℝ)*R^(2*z+2)+2 ≤ p/4 by
      have h := hmono (show 2*z+2 ≤ 2*(z+1)+1 by linarith)
      linarith only [h,hbase,hbig,hp])
  have hB : 1 ≤ B := Real.one_le_rpow (by norm_num) (zero_le_one.trans hbase)
  refine ⟨h₁,h₂,hB,by unfold block; positivity,?_,?_,h₃⟩
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hmono (by linarith))
  · have ht : tol+tol ≤ 1 := h₃.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (show -(7/4:ℝ)*p ≤ 0 by linarith))
    refine (add_le_add le_rfl (ht.trans hB)).trans ?_
    unfold B
    have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hbig
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one,mul_two] at hb
    exact hb

end Q484.MovingCompare