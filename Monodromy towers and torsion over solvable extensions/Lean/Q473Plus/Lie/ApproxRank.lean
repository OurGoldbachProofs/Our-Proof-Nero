import Q473Plus.Lie.Sandwich
import Q473Plus.Lie.BlockChange

namespace Q473Plus.Lie.Nearby
open Matrix
variable {I V F : Type} [Fintype I] [DecidableEq I] [CommRing V] [IsDomain V]
  [ValuationRing V] [Field F] [Algebra V F] [IsFractionRing V F]

theorem approx_rank (p δ : V) (a b n : ℕ) (hp : p ≠ 0) (hnp : ¬ IsUnit p)
    (hn : a+b < n) (hδ : δ^2 ∣ p^a)
    (P Q : Matrix I I F) (inv : Q * P = 1)
    (hint : ∀ i j, IsLocalization.IsInteger V (P i j))
    (hden : ∀ i j, IsLocalization.IsInteger V (algebraMap V F δ * Q i j))
    (X : Matrix I I V) (rep : Repeated (P * X.map (algebraMap V F) * Q))
    (entry : ∃ i j, IsUnit (X i j))
    (w u : I → V) (approx : ∀ i j, p^(n-b) ∣ X i j - w i * u j) : False := by
  obtain ⟨P',Q',inv',transfer⟩ := block_change δ P Q hint hden inv
  obtain ⟨i,j,hij⟩ := entry
  have h := repeated_transfer (p^(n-b)) δ P' Q' X inv' (transfer X rep) w u approx i j
  have hd : p^(n-b) ∣ δ^2 * 1 := by
    rw [mul_one]
    exact h.trans (by
      obtain ⟨z,hz⟩ := (hij.dvd : X i j ∣ (1 : V))
      exact ⟨z,by rw [mul_assoc,← hz,mul_one]⟩)
  exact depth_contradiction p δ 1 a 0 (n-b) (by omega) hp hnp hδ hd (by simp)
end Q473Plus.Lie.Nearby
