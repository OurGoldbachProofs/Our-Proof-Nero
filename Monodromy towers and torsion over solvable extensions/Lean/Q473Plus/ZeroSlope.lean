import Q473Plus.PrimaryStability
import Q473Plus.FixedLaw

namespace Q473Plus
open Filter
variable {X : Type*} [AddCommGroup X] (F : ℕ → AddSubgroup X) [∀ n, Finite (F n)]

theorem stable_of_periodic_card (mono : Monotone F) {q : ℕ} (hq : 0 < q)
    (cycle : ∀ᶠ n in atTop, Nat.card (F (n+q)) = Nat.card (F n)) :
    ∃ n, ∀ k ≥ n, F k = F n := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 cycle
  have h (t : ℕ) : Nat.card (F (n + t*q)) = Nat.card (F n) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul, ← add_assoc, hn _ (Nat.le_add_right _ _), ih]
  refine stable_of_bounded F mono ⟨Nat.card (F n), ?_⟩
  intro k
  have hk : k ≤ n + k*q :=
    (Nat.le_mul_of_pos_right k hq).trans (Nat.le_add_left _ _)
  rw [← h k]
  exact Nat.card_le_card_of_injective (AddSubgroup.inclusion (mono hk))
    (AddSubgroup.inclusion_injective _)

theorem stable_of_zero_slopes (mono : Monotone F) {N : Type} [Fintype N]
    {p q : ℕ} (hq : 0 < q) (a : ℕ → N → ℕ) (b : N → ℕ → ℚ)
    (per : ∀ j, Function.Periodic (b j) q)
    (law : ∀ᶠ h in atTop, Nonempty (F h ≃+ (∀ j, ZMod (p ^ a h j))) ∧
        ∀ j, (a h j : ℚ) = b j h) :
    ∃ n, ∀ k ≥ n, F k = F n := by
  apply stable_of_periodic_card F mono hq
  obtain ⟨n,hn⟩ := eventually_atTop.1 law
  filter_upwards [eventually_ge_atTop n] with k hk
  obtain ⟨⟨f⟩,hf⟩ := hn k hk
  obtain ⟨⟨g⟩,hg⟩ := hn (k+q) (hk.trans (Nat.le_add_right _ _))
  have he : a (k+q) = a k := by
    funext j
    exact_mod_cast ((hg j).trans (((per j) k).trans (hf j).symm))
  rw [Nat.card_congr g.toEquiv, Nat.card_congr f.toEquiv, he]

end Q473Plus
