import Mathlib

namespace Q484.Height
open Filter

theorem pool_cofinite (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (lower : ∀ᶠ t in atTop, ∀ p ∈ pool t, y t ≤ p)
    {P : Nat.Primes → Prop} (good : ∀ᶠ l in cofinite, P l) :
    ∀ᶠ t in atTop, ∀ p : ↥(pool t), P ⟨p.val, Fact.out⟩ := by
  have bad : {l : Nat.Primes | ¬ P l}.Finite := good
  obtain ⟨b,hb⟩ := (bad.image (fun l : Nat.Primes => l.val)).bddAbove
  filter_upwards [lower, hy.eventually (eventually_gt_atTop b)] with t ht hgt
  intro p
  by_contra hn
  have hp : p.val ≤ b := hb ⟨⟨p.val, Fact.out⟩,hn,rfl⟩
  exact (not_le_of_gt hgt) ((ht p.val p.property).trans hp)

end Q484.Height
