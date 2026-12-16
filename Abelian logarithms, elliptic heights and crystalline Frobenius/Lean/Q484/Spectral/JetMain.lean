import Q484.Spectral.ComplexChain

namespace Q484.Spectral
open Real Polynomial

variable {s d t : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem jetMainOfChain
    (a base : ℝ) (ha : 0 < a) (hb : 0 ≤ base)
    (φ : ((∀ i, siteBasis s d t i) → ℂ) → ℝ) (hn : ∀ T, 0 ≤ φ T)
    (M : (Fin s → Fin 2) → ℕ → Matrix ι ι ℂ)
    (R : Matrix ι (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) ι ℂ)
    (p : (∀ i, siteBasis s d t i) → Fin t → ℂ[X]) (z : ℂ)
    (h : ∀ y k, (p y k).eval z =
      (L * gaugeProduct (M (fun j => y (.inr j) k)) s * R)
        (y (.inl 1) k) (y (.inl 0) k))
    (bound : φ (chainOutput M R L) ≤ exp (base * log 2 / a)) :
    a * (log (φ (fun y => ∏ k, (p y k).eval z)) / log 2) ≤ base := by
  have eq : (fun y => ∏ k, (p y k).eval z) = chainOutput (t := t) M R L := by
    funext y
    exact Finset.prod_congr rfl fun k _ => h y k
  rw [eq]
  rcases (hn (chainOutput M R L)).eq_or_lt with hz | hp
  · simpa [← hz] using hb
  have hl := Real.log_le_log hp bound
  rw [Real.log_exp, le_div_iff₀ ha] at hl
  rw [← mul_div_assoc, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), mul_comm a]
  exact hl

end Q484.Spectral
