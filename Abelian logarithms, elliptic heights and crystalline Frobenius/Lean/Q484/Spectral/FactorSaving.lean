import Q484.Spectral.FactorExpense
import Q484.Spectral.PlaneSaving

namespace Q484.Spectral
open Real

theorem factorSaving_of_sum {s t : ℕ} {cost : ℕ → ℝ} {γ w : ℝ}
    (h : (t : ℝ) * ((∑ i : Fin (s+1), cost i.val) + γ / 2) ≤ w) :
    (t : ℝ) * ((∑ i, factorExpense s cost i) + γ / 2) ≤ w := by
  rw [factorExpense_sum]
  exact h

theorem factorSaving_copies {s t : ℕ} {cost : ℕ → ℝ} {γ w : ℝ}
    (h : (t : ℝ) * ((∑ i, factorExpense s cost i) + γ / 2) ≤ w) :
    (∑ j : Fin t × (Fin s ⊕ Bool), factorExpense s cost j.2) ≤ w - t * γ / 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [h]

theorem factorSaving {s d t : ℕ} {Ω : Type*}
    (φ : Ω → SiteTensor s d t → ℝ) (ω : Ω) (a : ℝ) (ha : 0 < a)
    (bit : Fin t → Fin s → (Fin 2 → Fin 2 → Fin 2 → ℂ) → ℝ)
    (data : Fin t → (Fin d → Fin d → ℂ) → ℝ)
    (mult : ∀ B D, φ ω (identityEdgeProduct B D) =
      ∏ k, (∏ i, bit k i (B k i)) * data k (D k))
    (x : ℕ → ℝ) (U C H γ v : ℝ)
    (hb : ∀ k (i : Fin s), bit k i sharedBit =
      exp (idealStation (U^20)⁻¹ (x (i.val+1)) * log 2 / a))
    (hd : ∀ k, data k (sharedData d) = exp (v * log 2 / a))
    (bounded : BddAbove (Set.range fun w =>
      a * (log (φ w (grouped s d t (identityPower s d t))) / log 2)))
    (hU : 8 ≤ U) (hs : (s : ℝ) ≤ U)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (h0 : x 0 = 0) (hend : x s = 1 / 2)
    (hx : ∀ i < s, 0 ≤ x (i+1) ∧ 1/2 - (U ^ 3)⁻¹ ≤ x (i+1) ∧ x (i+1) ≤ 1/2)
    (hmono : ∀ i < s, x i ≤ x (i + 1))
    (hdim : C + H ≤ (s : ℝ) + v + (U ^ 100)⁻¹) (hgap : 1 ≤ (s : ℝ) - 2 * H) :
    (t : ℝ) * ((∑ i, factorExpense s (edgeExpense s x U C H) i) + γ / 2) ≤
      planeValue φ a (identityPower s d t) := by
  rw [factorExpense_sum]
  exact planeSaving φ ω a ha bit data mult x U C H γ v hb hd bounded hU hs hg
    h0 hend hx hmono hdim hgap

end Q484.Spectral
