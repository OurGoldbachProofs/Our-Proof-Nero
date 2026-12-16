import Mathlib

namespace Q473Plus.Surface

noncomputable def correction (p L h : ℕ) : ℕ :=
  min (2 * L) (L + 1 + multiplicity p (2 ^ h - 1 : ℕ))

theorem level_hit {p h : ℕ} (hp : p ≠ 1) (hh : 0 < h) (k : ℕ) :
    k ≤ multiplicity p (2 ^ h - 1 : ℕ) ↔ 1 ≡ 2 ^ h [MOD p ^ k] := by
  have hlt : 1 < (2 : ℕ) ^ h := one_lt_pow₀ (by decide) hh.ne'
  rw [Nat.modEq_iff_dvd' hlt.le, Nat.pow_dvd_iff_le_multiplicity hp
    (Nat.sub_ne_zero_of_lt hlt)]

theorem level_order (m h : ℕ) :
    1 ≡ 2 ^ h [MOD m] ↔ orderOf (2 : ZMod m) ∣ h := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
    eq_comm, orderOf_dvd_iff_pow_eq_one]

theorem correction_max {p h : ℕ} (hp : p ≠ 1) (hh : 0 < h) (L : ℕ) :
    correction p L h = 2 * L ↔ orderOf (2 : ZMod (p ^ (L - 1))) ∣ h := by
  rw [← level_order, ← level_hit hp hh]
  unfold correction
  omega

theorem correction_period {p h s : ℕ} (hp : p ≠ 1) (hh : 0 < h) (L : ℕ)
    (hs : orderOf (2 : ZMod (p ^ (L - 1))) ∣ s) :
    correction p L (h+s) = correction p L h := by
  have hmod : 2 ^ (h+s) ≡ 2 ^ h [MOD p ^ (L-1)] := by
    rw [pow_add]
    simpa using (((level_order _ _).mpr hs).symm.mul_left (2 ^ h))
  have same (k : ℕ) (hk : k ≤ L-1) :
      k ≤ multiplicity p (2 ^ (h+s) - 1 : ℕ) ↔ k ≤ multiplicity p (2 ^ h - 1 : ℕ) := by
    rw [level_hit hp (by omega : 0 < h+s),level_hit hp hh]
    have H := hmod.of_dvd (pow_dvd_pow p hk)
    exact ⟨fun e => e.trans H,fun e => e.trans H.symm⟩
  have H₁ := (same (min (L-1) (multiplicity p (2 ^ (h+s) - 1 : ℕ))) (min_le_left _ _)).mp
    (min_le_right _ _)
  have H₂ := (same (min (L-1) (multiplicity p (2 ^ h - 1 : ℕ))) (min_le_left _ _)).mpr
    (min_le_right _ _)
  unfold correction
  omega

theorem correction_least {p L s : ℕ} (hp : p ≠ 1)
    (ho : 0 < orderOf (2 : ZMod (p ^ (L - 1))))
    (period : ∃ b, ∀ h ≥ b, correction p L (h+s) = correction p L h) :
    orderOf (2 : ZMod (p ^ (L - 1))) ∣ s := by
  obtain ⟨b,hb⟩ := period
  let n := orderOf (2 : ZMod (p ^ (L - 1)))
  have hn : 0 < n := ho
  have hg : b+1 ≤ n*(b+1) := Nat.le_mul_of_pos_left _ hn
  have hd : n ∣ n*(b+1) := dvd_mul_right _ _
  have e := (correction_max hp (by omega : 0 < n*(b+1)) L).mpr hd
  have f := (correction_max hp (by omega : 0 < n*(b+1)+s) L).mp
    ((hb _ (by omega : b ≤ n*(b+1))).trans e)
  exact (Nat.dvd_add_right hd).mp f

end Q473Plus.Surface
