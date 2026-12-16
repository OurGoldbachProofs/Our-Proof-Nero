import Mathlib

namespace Q473Plus.Effect.Atlas

theorem level_exists (m : ℕ) : ∃ u : ℕ, 48 * m < 3 ^ u := by
  exact ⟨48 * m, (Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)⟩

def level (m : ℕ) : ℕ := 3 ^ Nat.find (level_exists m)

theorem level_large (m : ℕ) : 12 * (4 * m) < level m := by
  rw [show 12 * (4 * m) = 48 * m by ring]
  exact Nat.find_spec (level_exists m)

theorem level_min (m u : ℕ) (h : 48 * m < 3 ^ u) : level m ≤ 3 ^ u :=
  Nat.pow_le_pow_right (by decide) (Nat.find_min' (level_exists m) h)

def degreeBound (m d : ℕ) := d * level m ^ ((2*m) * (2*m))

theorem degree_le {Γ : Type*} [Finite Γ] {m d e : ℕ} (he : e ≤ d)
    (ρ : Γ → Fin (2*m) → Fin (2*m) → ZMod (level m)) (hρ : Function.Injective ρ) :
    e * Nat.card Γ ≤ degreeBound m d := by
  letI : NeZero (level m) := ⟨(lt_of_le_of_lt (Nat.zero_le _) (level_large m)).ne'⟩
  refine Nat.mul_le_mul he ((Nat.card_le_card_of_injective ρ hρ).trans ?_)
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]

/-- Complexity of a closed affine chart, including inverse coordinates. -/
structure Chart where
  ambient : ℕ
  degree : ℕ

def sigma (c : Chart) (D : ℕ) := max D (max c.ambient c.degree)

def atlasCount {k : ℕ} (charts : Fin k → Chart) (m d : ℕ) :=
  max 1 (∑ i, ack 23 (sigma (charts i) (degreeBound m d) + 1))

theorem sum_charts {k : ℕ} (charts : Fin k → Chart) (m d : ℕ)
    {Y : Type*} [Finite Y] (X : Fin k → Type*) [∀ i, Finite (X i)]
    (encode : Y → Σ i, X i) (hinj : Function.Injective encode)
    (D : ℕ) (hD : D ≤ degreeBound m d)
    (count : ∀ i σ, D ≤ σ → (charts i).ambient ≤ σ → (charts i).degree ≤ σ →
      Nat.card (X i) ≤ ack 23 (σ+1)) :
    Nat.card Y ≤ atlasCount charts m d := by
  classical
  letI : ∀ i, Fintype (X i) := fun _ => Fintype.ofFinite _
  apply (Nat.card_le_card_of_injective encode hinj).trans
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply le_trans _ (le_max_right _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [← Nat.card_eq_fintype_card]
  exact count i _ (hD.trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

end Q473Plus.Effect.Atlas
