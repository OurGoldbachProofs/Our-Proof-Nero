import Q484.Readout.DirectionalTaylor
import Q484.Readout.DirectionalJet
import Q484.Readout.WordDegree
import Q484.Readout.AnalyticExpansion

open Filter Topology
namespace Q484.Readout
noncomputable section

variable {F R : Type} [Field F] {d : ℕ}

def algebraicJet (D : Fin d → R → R) (ev : R → F) (s : R) (k : Fin d → ℕ) : F :=
  wordCoefficient (fun a : Fin (∑ i, k i) → Fin d =>
    ev (wordDeriv D a s) / ((∑ i, k i).factorial : F)) k

theorem algebraicJet_series (σ : F →+* ℂ)
    (D : Fin d → R → R) (ev : R → F) (f : R → (Fin d → ℂ) → ℂ)
    (h0 : ∀ s, f s 0 = σ (ev s))
    (hD : ∀ (z : Fin d → ℂ) s, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun u : ℂ => f s (u • z)) (∑ i, z i * f (D i s) (t • z)) t)
    (s : R) (ha : AnalyticAt ℂ (f s) 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : Fin d → ℂ, ‖z‖ < r →
      HasSum (fun k => σ (algebraicJet D ev s k) * ∏ i, z i ^ k i) (f s z) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨r,hr,hs⟩ := hasFPowerSeriesAt_wordExpansion hp
  let a := fun w : Σ n : ℕ, Fin n → Fin d => p w.1 (fun j => Pi.single (w.2 j) 1)
  refine ⟨r,hr,fun z hz => (collectWords_hasSum a z (hs z hz)).congr_fun ?_⟩
  intro k
  apply congrArg (fun c => c * ∏ i, z i ^ k i)
  rw [collectWords_eq_wordCoefficient]
  let n := ∑ i, k i
  let b := fun u : Fin n → Fin d => σ (ev (wordDeriv D u s)) / (n.factorial : ℂ)
  have he : σ (algebraicJet D ev s k) = wordCoefficient b k := by
    simp only [algebraicJet, wordCoefficient, map_sum, apply_ite σ, map_zero, map_div₀,
      map_natCast, b, n]
  rw [he]
  apply wordCoefficient_unique
  intro y
  change (∑ u : Fin n → Fin d, b u * ∏ j, y (u j)) =
    ∑ u : Fin n → Fin d, p n (fun j => Pi.single (u j) 1) * ∏ j, y (u j)
  rw [← wordExpansion, directional_taylor hp y n, directionalJet f D y (hD y) n s,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  rw [h0]
  exact div_mul_eq_mul_div _ _ _

end
end Q484.Readout
