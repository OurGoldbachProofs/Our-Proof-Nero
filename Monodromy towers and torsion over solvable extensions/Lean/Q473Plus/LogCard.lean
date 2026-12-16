import Q473Plus.PrimaryTower
open Filter
namespace Q473Plus

def LogLaw (f : ℕ → ℝ) : Prop :=
  ∃ (s : ℝ) (q : ℕ) (b : ℕ → ℝ), 0 < q ∧ Function.Periodic b q ∧
    ∀ᶠ h in atTop, f h = s * 2^h + b h

theorem sum_log_law {P : Type*} [Fintype P] (f : P → ℕ → ℝ)
    (hf : ∀ p, LogLaw (f p)) : LogLaw (fun n => ∑ p, f p n) := by
  classical
  unfold LogLaw at *
  choose s q b pos per law using hf
  refine ⟨∑ p, s p, ∏ p, q p, fun n => ∑ p, b p n,
    Finset.prod_pos (fun i _ => pos i), ?_, ?_⟩
  · intro n
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem q hi
    rw [hk,mul_comm]
    exact (per i).nat_mul k n
  · filter_upwards [eventually_all.mpr law] with n hn
    simp only [hn, Finset.sum_add_distrib, Finset.sum_mul]

theorem log_card_pi {P : Type*} [Fintype P] (M : P → Type*) [∀ p, Finite (M p)]
    [∀ p, Nonempty (M p)] :
    Real.log (Nat.card (∀ p, M p)) = ∑ p, Real.log (Nat.card (M p)) := by
  classical
  letI : ∀ p, Fintype (M p) := fun p => Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi, Nat.cast_prod]
  exact Real.log_prod (fun i _ => by exact_mod_cast (Fintype.card_pos (α := M i)).ne')

theorem log_cyclic_law {p : ℕ} (hp : p.Prime) {e : ℕ → ℕ} {r : ℚ} {q : ℕ}
    (hq : 0 < q) (b : ℕ → ℚ) (per : Function.Periodic b q)
    (law : ∀ᶠ h in atTop, (e h : ℚ) = r * 2^h + b h) :
    LogLaw (fun h => Real.log (Nat.card (ZMod (p ^ e h)))) := by
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨r * Real.log p,q,fun h => (b h : ℝ) * Real.log p,hq,
    fun h => by simp only [per h],?_⟩
  filter_upwards [law] with h he
  have eq : (e h : ℝ) = (r : ℝ) * 2^h + b h := by exact_mod_cast he
  rw [Nat.card_zmod, Nat.cast_pow, Real.log_pow, eq]
  ring

end Q473Plus

