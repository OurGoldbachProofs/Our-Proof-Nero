import Q473Plus.ActiveMinimum
namespace Q473Plus
open Filter

theorem active_coordinates {I S N : Type*} [Finite S] [Finite I] [Finite N]
    (phase : ℕ → S) (D : ℕ → I → ℤ) (ρ : I → ℚ) (β : S → I → ℚ)
    (depth : ∀ᶠ n in atTop, ∀ k, (D n k : ℚ) = ρ k * 2^n + β (phase n) k)
    (T : N → Finset I) (ht : ∀ j, (T j).Nonempty) :
    ∃ c : S → N → ℚ, ∀ᶠ n in atTop, ∀ j,
      (↑((T j).inf' (ht j) (D n)) : ℚ) =
        (T j).inf' (ht j) ρ * 2^n + c (phase n) j := by
  choose b hb using fun j => active_minimum phase D ρ β depth (T j) (ht j)
  exact ⟨fun s j => b j s,eventually_all.mpr hb⟩

theorem active_refinement {I S N : Type*} [Finite S] [Finite I] [Finite N]
    (u : ℕ → S) {q : ℕ} (hq : 0 < q) (cycle : ∀ᶠ n in atTop, u (n+q) = u n)
    (D : ℕ → I → ℤ) (ρ : I → ℚ) (β : I → ℕ → ℚ)
    (per : ∀ i, Function.Periodic (β i) q)
    (depth : ∀ i, ∀ᶠ n in atTop, (D n i : ℚ) = ρ i * 2^n + β i n)
    (T : N → Finset I) (ht : ∀ j, (T j).Nonempty) :
    ∃ (phase : ℕ → S × Fin q) (b : S × Fin q → I → ℚ) (c : S × Fin q → N → ℚ),
      (∀ᶠ n in atTop, phase (n+q) = phase n) ∧ (∀ n, (phase n).1 = u n) ∧
      (∀ᶠ n in atTop, ∀ k, (D n k : ℚ) = ρ k * 2^n + b (phase n) k) ∧
      ∀ᶠ n in atTop, ∀ j, (↑((T j).inf' (ht j) (D n)) : ℚ) =
        (T j).inf' (ht j) ρ * 2^n + c (phase n) j := by
  obtain ⟨phase,b,hp,hu,hb⟩ := phase_refinement u q hq cycle I β per
  have hd : ∀ᶠ n in atTop, ∀ k, (D n k : ℚ) = ρ k * 2^n + b (phase n) k := by
    filter_upwards [eventually_all.mpr depth] with n hn
    intro k
    rw [hb,hn]
  obtain ⟨c,hc⟩ := active_coordinates phase D ρ b hd T ht
  exact ⟨phase,b,c,hp,hu,hd,hc⟩
end Q473Plus
