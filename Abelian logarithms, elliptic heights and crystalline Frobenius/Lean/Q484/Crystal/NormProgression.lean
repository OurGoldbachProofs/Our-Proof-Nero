import Q484.Crystal.NormNonsquare

namespace Q484.Crystal

theorem modEq_tangent_shift (p : ℕ) {m r : ℤ} (hm : m ≡ r [ZMOD (p : ℤ)])
    {k : Type*} [Field k] [CharP k p] (α : k) :
    α + (m : k) = α + (r : k) := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hm
  have h := congrArg (fun z : ℤ => (z : k)) hq
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero k p,
    zero_mul, sub_eq_zero] at h
  rw [h]

theorem norm_progression (p : ℕ) [Fact p.Prime] (t n r : ℤ) (h : t ^ 2 < 4 * n) :
    ∃ m : ℤ, m ≡ r [ZMOD (p : ℤ)] ∧
      0 < m ^ 2 + t * m + n ∧
      (∀ b : ℤ, b ^ 2 ≠ m ^ 2 + t * m + n) ∧
      m ^ 2 + t * m + n ≡ r ^ 2 + t * r + n [ZMOD (p : ℤ)] := by
  let q := max 0 (max 0 (4 * n - t ^ 2 - t) - r)
  let m := r + (p : ℤ) * q
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq : 0 ≤ q := le_max_left _ _
  have hl : max 0 (4 * n - t ^ 2 - t) - r ≤ q := le_max_right _ _
  have hm : max 0 (4 * n - t ^ 2 - t) ≤ m := by
    unfold m
    nlinarith
  have he : m ≡ r [ZMOD (p : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-q, by unfold m; ring⟩
  refine ⟨m, he, ?_, norm_nonsquare_of_large t n h m (le_trans (le_max_right _ _) hm)
    (le_trans (le_max_left _ _) hm), ?_⟩
  · nlinarith [sq_nonneg (2 * m + t)]
  · exact ((he.pow 2).add (Int.ModEq.refl t |>.mul he)).add (Int.ModEq.refl n)

end Q484.Crystal
