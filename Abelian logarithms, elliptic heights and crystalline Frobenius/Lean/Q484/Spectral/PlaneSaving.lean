import Q484.Spectral.NetworkSaving
import Q484.Spectral.IdentityEdges

namespace Q484.Spectral
open Real

theorem planeSaving {s d t : ℕ} {Ω : Type*}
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
    (t : ℝ) * ((∑ i : Fin (s+1), edgeExpense s x U C H i.val) + γ / 2) ≤
      planeValue φ a (identityPower s d t) := by
  refine networkSaving s t x U C H γ v _ hU hs hg h0 hend hx hmono hdim hgap ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i => idealStation (U^20)⁻¹ (x (i+1))) s]
  exact identityPlaneLower φ ω a ha bit data mult
    (fun i => idealStation (U^20)⁻¹ (x (i.val+1))) v hb hd bounded

end Q484.Spectral
