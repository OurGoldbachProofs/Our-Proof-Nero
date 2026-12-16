import Q473Plus.PositiveSlope
import Q473Plus.AllPrimes

namespace Q473Plus
open Filter Q473.Main Q473.Fields Q473.Variety
variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  [∀ h, Finite (torsionOver A (solvableLayer K h))]

theorem primary_finite_iff_zero {p q : ℕ} (hp : p.Prime) (hq : 0 < q)
    {N : Type} [Fintype N] (a : ℕ → N → ℕ) (b : N → ℕ → ℚ) (r : N → ℚ)
    (pos : ∀ j, 0 ≤ r j) (per : ∀ j, Function.Periodic (b j) q)
    (law : ∀ᶠ h in atTop, Nonempty (PrimaryTower A p h ≃+ (∀ j, ZMod (p ^ a h j))) ∧
        ∀ j, (a h j : ℚ) = r j * 2^h + b j h) :
    Finite (primaryPart (SolTorsion A) p) ↔ ∀ j, r j = 0 := by
  letI : ∀ n, Finite (PrimaryTower A p n) := fun n => primaryFinite A p n
  refine (stabilizes_iff_finite (PrimaryTower A p) (primaryMono A p) (primaryCover A p)).symm.trans ?_
  constructor
  · intro h
    exact zero_of_stable _ h hp hq a b r pos per law
  · intro hz
    apply stable_of_zero_slopes (PrimaryTower A p) (primaryMono A p) (p := p) hq a b per
    filter_upwards [law] with n hn
    exact ⟨hn.1,fun j => by simpa [hz] using hn.2 j⟩

theorem fixed_stability (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (support : ∀ p : ℕ, p.Prime → p ∉ S → ∀ x : SolTorsion A, p • x = 0 → x = 0)
    (law : ∀ p ∈ S, LocalSpectrum A p) :
    ∃ r : ↥S → Fin (2*A.dim) → ℚ,
      (∀ p, ∃ (a : ℕ → Fin (2*A.dim) → ℕ) (b : Fin (2*A.dim) → ℕ → ℚ) (q : ℕ),
        0 < q ∧ (∀ j, Function.Periodic (b j) q) ∧ (∀ h, Monotone (a h)) ∧
        (∀ j, 0 ≤ r p j) ∧
        ∀ᶠ h in atTop, Nonempty (PrimaryTower A p.val h ≃+ (∀ j, ZMod (p.val ^ a h j))) ∧
          ∀ j, (a h j : ℚ) = r p j * 2^h + b j h) ∧
      ((∃ n, ∀ k ≥ n, layers A k = layers A n) ↔ ∀ p j, r p j = 0) := by
  unfold LocalSpectrum at law
  choose a r b q hq hb ha hr he using fun p : ↥S => law p p.property
  refine ⟨r,fun p => ⟨a p,b p,q p,hq p,hb p,ha p,hr p,he p⟩,?_⟩
  rw [stable_iff_primary_finite A S hp support]
  have h (p : ↥S) := primary_finite_iff_zero A (hp p p.property) (hq p) (a p) (b p)
    (r p) (hr p) (hb p) (he p)
  exact ⟨fun hf p => (h p).mp (hf p p.property), fun hz p hm => (h ⟨p,hm⟩).mpr (hz ⟨p,hm⟩)⟩
end Q473Plus

