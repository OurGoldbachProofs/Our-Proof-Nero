import Mathlib

namespace Q484.Smooth

variable {α R K σ : Type*} {d : ℕ} (p : α → R → Option (Fin d))

def multiJetWord (i : α) (r : R) : List (Fin d) := (p i r).toList

theorem multiJetWord_length (i : α) (r : R) :
    (multiJetWord p i r).length ≤ 1 := by
  unfold multiJetWord
  cases p i r <;> simp

variable [Fintype R]

theorem multiJetWord_prod (i : α) (z : R → Fin d → ℂ) :
    (∏ r, ((multiJetWord p i r).map (z r)).prod) =
      ∏ r, ((p i r).map (z r)).getD 1 := by
  apply Finset.prod_congr rfl
  intro r _
  unfold multiJetWord
  cases p i r <;> simp

theorem multiJetSymbol [Field K] [Fintype α] (τ : K →+* ℂ) (q : α → ℂ × (σ → ℂ))
    (c : ℂ) (v : α → σ → K) (hv : ∀ i j, τ (v i j) = c * (q i).2 j)
    (z : R → Fin d → ℂ) :
    (c • (∑ i, (∏ r, ((p i r).map (z r)).getD 1) • q i)).2 =
      ∑ i, (∏ r, ((multiJetWord p i r).map (z r)).prod) • (fun j => τ (v i j)) := by
  rw [Finset.smul_sum]
  change (AddMonoidHom.snd ℂ (σ → ℂ)) (∑ i,
    c • ((∏ r, ((p i r).map (z r)).getD 1) • q i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [multiJetWord_prod]
  funext j
  change c * ((∏ r, ((p i r).map (z r)).getD 1) * (q i).2 j) =
    (∏ r, ((p i r).map (z r)).getD 1) * τ (v i j)
  rw [hv, mul_left_comm]

end Q484.Smooth
