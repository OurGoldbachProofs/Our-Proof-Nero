import Q484.Mixed.SeriesProduct

namespace Q484.Mixed
noncomputable section

variable {α V F L : Type*} [Fintype α] [Field F]

/-- Index the factors of a monomial by the occurrences of its variables. -/
def seriesMonomial (d : α →₀ ℕ) (P : α → ℕ → MvPolynomial V F) (h : ℕ) :
    MvPolynomial V F :=
  seriesProduct Finset.univ (fun u : Σ i : α, Fin (d i) => P u.1) h

theorem seriesMonomial_degree (d : α →₀ ℕ) (P : α → ℕ → MvPolynomial V F)
    (hdeg : ∀ i h, (P i h).totalDegree ≤ h) (h : ℕ) :
    (seriesMonomial d P h).totalDegree ≤ h :=
  seriesProduct_degree Finset.univ (fun u : Σ i : α, Fin (d i) => P u.1)
    (fun u _ => hdeg u.1) h

theorem seriesMonomial_card (d : α →₀ ℕ) :
    Fintype.card (Σ i : α, Fin (d i)) = d.degree := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  change (∑ i, d i) = d.sum (fun _ n => n)
  rw [Finsupp.sum_fintype _ _ (by simp)]

theorem seriesMonomial_hasSum [NormedField L] [CompleteSpace L]
    [IsUltrametricDist L] (d : α →₀ ℕ) (P : α → ℕ → MvPolynomial V F)
    (φ : MvPolynomial V F →+* L) (a : α → L) (H : ℝ)
    (hs : ∀ i, HasSum (fun h => φ (P i h)) (a i))
    (hb : ∀ i h, ‖φ (P i h)‖ ≤ H * (1/2 : ℝ)^h) :
    HasSum (fun h => φ (seriesMonomial d P h)) (∏ i, a i ^ d i) ∧
      ∀ h : ℕ, ‖φ (seriesMonomial d P h)‖ ≤ H ^ d.degree * (1/2 : ℝ)^h := by
  have ht := seriesProduct_hasSum Finset.univ (fun u : Σ i : α, Fin (d i) => P u.1)
    φ (fun u => a u.1) (fun _ => H) (fun u _ => hs u.1) (fun u _ => hb u.1)
  have he : (∏ u : Σ i : α, Fin (d i), a u.1) = ∏ i, a i ^ d i := by
    rw [Fintype.prod_sigma]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [he, Finset.prod_const, Finset.card_univ, seriesMonomial_card] at ht
  exact ht

end
end Q484.Mixed
