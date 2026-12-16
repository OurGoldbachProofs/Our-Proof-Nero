import Q473.Main.Cardinality

namespace Q473Plus.Lie
open Q473 Q473.Main Q473.Fields Q473.Variety

def torsionBound (g P : ℕ) (e : ℕ → ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (P+1)).filter Nat.Prime, p ^ (2*g*e p)

theorem torsionBound_spec {g d P h : ℕ} (e : ℕ → ℕ)
    (hb : Supported g d P)
    (he : ∀ p, Nat.Prime p → p ≤ P → Primary g d p h (e p))
    (hc : ∀ i : Member g d, ∀ n : ℕ, 0 < n →
      Finite ↥(division i.variety.Points n) ∧
      Nat.card ↥(division i.variety.Points n) ≤ n ^ (2 * g))
    (i : Member g d) :
    Finite ↥(torsionOver i.variety (solvableLayer i.K h)) ∧
      Nat.card ↥(torsionOver i.variety (solvableLayer i.K h)) ≤ torsionBound g P e := by
  refine fixedTorsion_cardinality (action i.variety) (solvableLayer i.K h).fixingSubgroup g h
    (derivedSeries_le_layer_fixingSubgroup i.K h) ((Finset.range (P+1)).filter Nat.Prime) e
    (fun p hp => (Finset.mem_filter.mp hp).2) ?_ ?_ (hc i)
  · intro p hp x hx hk hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hb i p hp x hx hk h hf)), hp⟩
  · intro p hp k x hk hf
    obtain ⟨hm, hprime⟩ := Finset.mem_filter.mp hp
    exact he p hprime (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) i k x hf hk

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

private theorem action_nsmul (a : G) (m : ℕ) (x : M) :
    a • (m • x) = m • (a • x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, smul_add, ih, succ_nsmul]

private theorem commute_on_square (H : Subgroup G) (m : ℕ)
    (fixes : ∀ a ∈ H, ∀ z : M, m • z = 0 → a • z = z)
    (a : G) (ha : a ∈ H) (b : G) (hb : b ∈ H)
    (z : M) (hz : m • (m • z) = 0) :
    a • (b • z) = b • (a • z) := by
  have diff (c : G) (hc : c ∈ H) : m • (c • z - z) = 0 := by
    rw [smul_sub, ← action_nsmul c m z, fixes c hc _ hz, sub_self]
  have h₁ := fixes a ha _ (diff b hb)
  have h₂ := fixes b hb _ (diff a ha)
  rw [smul_sub] at h₁ h₂
  exact sub_eq_zero.mp (by
    calc
      _ = (a • (b • z) - a • z - (b • z - z)) -
          (b • (a • z) - b • z - (a • z - z)) := by abel
      _ = 0 := by rw [h₁, h₂, sub_self, sub_self, sub_self])

/-- Rational two-torsion propagates up the derived tower. -/
theorem derived_fixes_two_power
    (base : ∀ a : G, ∀ z : M, (2 : ℕ) • z = 0 → a • z = z)
    (h : ℕ) : ∀ a ∈ Subgroup.derivedSeries G h, ∀ z : M,
      (2 ^ (2 ^ h) : ℕ) • z = 0 → a • z = z := by
  induction h with
  | zero =>
    intro a _ z hz
    exact base a z (by simpa using hz)
  | succ h ih =>
    intro c hc x hx
    rw [pow_succ (2 : ℕ) h, mul_two, pow_add, mul_smul] at hx
    rw [Subgroup.derivedSeries_succ] at hc
    suffices Subgroup.derivedSeries G (h+1) ≤ MulAction.stabilizer G x by
      rw [Subgroup.derivedSeries_succ] at this
      exact this hc
    rw [Subgroup.derivedSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro a ha b hb
    change (a * b * a⁻¹ * b⁻¹) • x = x
    simp only [mul_smul]
    rw [commute_on_square _ _ ih a ha b hb _ (by
      rw [← action_nsmul a⁻¹, ← action_nsmul b⁻¹, ← action_nsmul a⁻¹, ← action_nsmul b⁻¹,
        hx, smul_zero, smul_zero])]
    simp

end Q473Plus.Lie
