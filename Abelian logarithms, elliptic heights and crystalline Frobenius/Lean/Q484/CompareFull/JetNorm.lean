import Q484.CompareFull.PrincipalNorm

namespace Q484.CompareFull
open Q484.Scales Q484.Smooth Q484.Compression Filter
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 8192

private theorem removeJetFactor {a c b x y z : ℝ} {n t : ℕ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b) (hx : 0 ≤ x) (hxy : x ≤ y)
    (ht : 0 < t) (h : (t:ℝ)*(1+c*(a*y^n*b))^t ≤ z) :
    (1+a*c*b*x^n)^t ≤ z := by
  have hy := hx.trans hxy
  calc
    _ ≤ (1+a*c*b*y^n)^t := by gcongr
    _ = (1+c*(a*y^n*b))^t := by ring
    _ ≤ _ := (le_mul_of_one_le_left (by positivity)
      (show 1 ≤ (t:ℝ) by exact_mod_cast ht)).trans h

theorem jetNorm {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (A : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    ∀ {b : ℝ}, 0 ≤ b → b ≤ (m:ℝ)^A →
      (1 + Fintype.card (↥(allSelections (Fin k) (β × Fin d))) *
        (Fintype.card (P₁ ⊕ (Fin k → β)) : ℝ) * b *
        (1 + J₀ : ℝ)^Fintype.card (Fin k × β)) ^ (J + full.card * (m-1)) ≤
          (2:ℝ)^((m:ℝ)*R^45) := by
  filter_upwards [principalNorm scale (show 0 < k by omega) d (max A 0),
    scale.m_top.eventually (eventually_ge_atTop 1)] with i norm hm
  intro m β R J₀ J P₁ full b hb hb'
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hm₀ := zero_lt_one.trans_le hm₁
  have hR : 0 < R := smoothR_pos _
  have hJ : 0 < J := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨_,_,_,hbase,_,_,_,hmask,_⟩ := norm (B := 1) le_rfl
    (Real.one_le_rpow hm₁ (le_max_right _ _)) hb
    (hb'.trans (Real.rpow_le_rpow_of_exponent_le hm₁ (le_max_left _ _)))
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast hdim
  have hN : 1 ≤ ((m^k:ℕ):ℝ) := by rw [Nat.cast_pow]; exact one_le_pow₀ hm₁
  have hJ₀ : 1 + (J₀:ℝ) ≤ Real.exp (R^2) := by
    refine le_trans (add_le_add le_rfl ?_) hbase
    rw [one_mul]
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hN).trans
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
        (le_mul_of_one_le_left (by positivity) hd))
  exact removeJetFactor (Nat.cast_nonneg _) (Nat.cast_nonneg _) hb (by positivity)
    hJ₀ (Nat.add_pos_left hJ _) hmask

#print axioms jetNorm
end Q484.CompareFull
