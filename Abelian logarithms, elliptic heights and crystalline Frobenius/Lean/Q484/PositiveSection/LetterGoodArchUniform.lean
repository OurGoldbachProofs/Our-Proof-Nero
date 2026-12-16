import Q484.Local.ArchFraction
import Q484.Readout.LetterRadius

namespace Q484.PositiveSection
open Q484.Local Q484.Readout Q484.Division Filter
open scoped Classical Fin.CommRing

theorem letterGoodArchUniform {ι : Type} [Fintype ι] {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop)
    (P : ι → ℕ → ℕ → ℝ → Prop)
    (mono : ∀ i b j x y, x ≤ y → P i b j x → P i b j y)
    (h : ∀ i, ∃ (B : ℝ) (r : ℕ), 1 ≤ B ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      P i b j (max 2 (B * ((8 * (R j ^ b)⁻¹)^r)⁻¹))) :
    ∃ r : ℕ, ∀ᶠ b : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      ∀ i, P i b j (R j ^ (b*r+1)) := by
  choose B r hB hp using h
  refine ⟨∑ i, r i, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hp] with b hb
  apply Filter.eventually_all.mpr
  intro i
  filter_upwards [hb i, hR.eventually (eventually_ge_atTop 1),
    letterRadius b 0 (r i) 0 (hB i) (le_refl 1) (le_refl 1) hR] with j hj h₁ hw
  refine mono i b j _ _ ?_ hj
  have hi : r i ≤ ∑ t, r t :=
    Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hbound := hw.2.2.2.2.2
  rw [pow_zero, mul_one] at hbound
  exact hbound.trans (pow_le_pow_right₀ h₁ (Nat.add_le_add_right (Nat.mul_le_mul_left b hi) 1))

theorem letterGoodArchFraction {n N k q : ℕ} [NeZero N] {W : Type}
    (hk : 0 < k) (R : ℝ) (w : ℕ) (hq : q * (k * (n+1)) ≤ ⌊R⌋₊ ^ 40)
    (height : W → FullGrid (Fin n) N → ℝ)
    (h : ∀ l, ∃ bad : Fin N → Finset (Fin n → ZMod N),
      (∀ t, (bad t).card * ⌊R⌋₊ ^ 40 ≤ Nat.card (Fin n → ZMod N)) ∧
      ∀ x : FullGrid (Fin n) N, x.2.1 ∉ bad x.1 → (∀ j, x.2.2 j ∉ bad 0) →
        height l x ≤ R ^ w) :
    ∃ arch : W → (Fin k → FullGrid (Fin n) N) → Prop,
      (∀ l x, (Finset.univ.filter fun a : Fin k × Option (Fin n) → Fin n → ZMod N =>
        ¬ arch l (x + orderedTorsionEmbed (Fin n) N k a)).card * q ≤
          Fintype.card (Fin k × Option (Fin n) → Fin n → ZMod N)) ∧
      ∀ l x, arch l x → ∀ i, height l (x i) ≤ R ^ w := by
  choose bad hbad hh using h
  refine ⟨fun l => archGridGood (fun t y => y ∉ bad l t), ?_, ?_⟩
  · intro l x
    exact archFraction hk _ (bad l) (fun _ _ hy => hy)
      (fun t => (Nat.mul_le_mul_left _ hq).trans (hbad l t)) x
  · intro l x hx i
    exact hh l (x i) (hx i).1 (hx i).2

end Q484.PositiveSection
