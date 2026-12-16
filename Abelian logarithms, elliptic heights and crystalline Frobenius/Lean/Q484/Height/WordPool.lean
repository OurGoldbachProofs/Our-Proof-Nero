import Q484.Height.WordImage
import Q484.Height.PoolCofinite
import Q484.Height.CofiniteCast

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Upper Q484.Stopping Filter

local instance wordPrime (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

abbrev wordPoolPrime {s : Finset ℕ} (p : ↥s) [Fact p.val.Prime] : Nat.Primes :=
  ⟨p.val, Fact.out⟩

variable {I : Type} [LinearOrder I] [Fintype I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]

theorem word_pool_image (d : ℕ) (e n : ℤ) (hn : n ≠ 0)
    {Γ : Nat.Primes → Type} [∀ l, Group (Γ l)]
    (ρ : ∀ l, Γ l →* Equiv.Perm (MOneCoords I (ZMod l.val)))
    (lifts : ∀ᶠ l : Nat.Primes in cofinite,
      ∀ (u : I → ZMod l.val × ZMod l.val) (c : PairIndex I → ZMod l.val),
      ∃ γ : Γ l, ∀ z, withPureCopies (ρ l) γ z =
        heisenberg (e : ZMod l.val) (n : ZMod l.val) u c z)
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (lower : ∀ᶠ t in atTop, ∀ p ∈ pool t, y t ≤ p)
    {G : ℕ → Type} [∀ t, Group (G t)] {N : ℕ → ℕ}
    (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t)
    (σ : ∀ t, G t →* CoordinateAut (Col I (PairIndex I)) (N t))
    (restrict : ∀ t, ∀ p : ↥(pool t), Γ (wordPoolPrime p) → G t)
    (compatible : ∀ᶠ t in atTop, ∀ p : ↥(pool t), ∀ γ x,
      reduceRepresentation (hd t p) (σ t) (restrict t p γ) x =
      markRescale (n : ZMod p.val) (withPureCopies (ρ (wordPoolPrime p)) γ
        (unscaleMark (n : ZMod p.val) x))) :
    ∀ᶠ t in atTop, ∀ p : ↥(pool t), (n : ZMod p.val) ≠ 0 ∧
      ∀ (u : I → ZMod p.val × ZMod p.val) (c : PairIndex I → ZMod p.val),
        ∃ g : G t, ∀ x, reduceRepresentation (hd t p) (wordRepresentation d (σ t)) g x =
          (Matrix.of fun i j : MarkWord I (PairIndex I) d =>
            ∏ k, markFieldMatrix (fun a : PairIndex I => a.val.1) (fun a => a.val.2)
              (e : ZMod p.val) (n : ZMod p.val) u c (i k) (j k)).mulVec x := by
  filter_upwards [pool_cofinite pool y hy lower lifts,
    pool_cofinite pool y hy lower (cofinite_cast n hn), compatible] with t ht hn' hc
  intro p
  exact ⟨hn' p,word_image d (hd t p) (σ t) e n (hn' p)
    (ρ (wordPoolPrime p)) (ht p) (restrict t p) (hc p)⟩

end Q484.Height
