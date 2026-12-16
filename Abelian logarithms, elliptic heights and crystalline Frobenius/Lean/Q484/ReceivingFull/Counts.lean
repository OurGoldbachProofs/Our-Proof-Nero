import Q484.ReceivingFull.RaiseSelection

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.Scales
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.ReceivingFull

theorem eventually_counts {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {K : Type} [Field K] [NumberField K] (place : Ideal (𝓞 K)) [place.IsMaximal]
    (n : ℕ) {k : ℕ} (hk : 0 < k) (c B : ℕ) :
    ∀ᶠ r in atTop,
    let R := smoothR (m r)
    let N := m r^k
    let s := ⌈R^31⌉₊^2
    s ^ receivingCount n c ≤ N ∧ receivingCount n c ≤ s ∧
    0 < N ∧ ⌊R^20⌋₊ ≤ N ∧ (n+1)*(2*B)*N ≤ N^2 ∧
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra K F],
      Module.finrank K F ≤ N^(n^2+n+1) →
      3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
        Fintype.card (FullGrid (Fin n) N)) * s.choose (receivingCount n c)) <
        N^(receivingCount n c) := by
  filter_upwards [hm.eventually (simultaneous_small zero_lt_one 1 (receivingCount n c)),
    hm.eventually (simultaneous_budget hk zero_lt_one le_rfl (receivingCount n c) ((n+1)*(2*B)) 0),
    hm.eventually (eventually_ge_atTop (6 * Module.finrank ℚ K)),
    hm.eventually (eventually_ge_atTop 2),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 1)] with r hsmall haux hK hm₂ hR
  intro R N s
  have hN : m r ≤ N := Nat.le_self_pow hk.ne' _
  have hn : 1 < N := hm₂.trans hN
  change ((1*s^receivingCount n c:ℕ):ℝ) < (m r:ℝ)^(1:ℝ) at hsmall
  rw [one_mul,Real.rpow_one] at hsmall
  have hs : s^receivingCount n c ≤ N :=
    (show s^receivingCount n c < m r by exact_mod_cast hsmall).le.trans hN
  obtain ⟨hl,hq,_,_,hb⟩ := haux
  rw [Real.rpow_one,Nat.floor_natCast] at hq hb
  have hr : ⌊R^20⌋₊ ≤ N := by
    have h₁ : ⌊R^20⌋₊ ≤ ⌈R^31⌉₊ := by
      apply (Nat.cast_le (α := ℝ)).mp
      exact (Nat.floor_le (by positivity : 0 ≤ R^20)).trans
        ((pow_le_pow_right₀ (show 1 ≤ R from hR) (by decide : 20 ≤ 31)).trans (Nat.le_ceil _))
    exact h₁.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hq))
  refine ⟨hs,hl,Nat.zero_lt_of_lt hn,hr,hb,?_⟩
  intro inst F _ _ _ hf
  exact grid_simultaneous_budget place n N (hK.trans hN) hf hn (a := 1) (by rw [pow_one])
    hq (by unfold receivingCount; omega)

#print axioms eventually_counts
end Q484.ReceivingFull
