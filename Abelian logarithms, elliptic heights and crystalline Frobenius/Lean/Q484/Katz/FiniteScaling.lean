import Q484.Katz.FiniteModel

namespace Q484.Katz
open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

theorem algebraicScaling {d : PadicComplex p} (hd : IsAlgebraic ℚ d) (hne : d ≠ 0) :
    ∃ u : (PadicComplex p)ˣ, (u : PadicComplex p) ^ 12 = d ∧
      IsAlgebraic ℚ (u : PadicComplex p) := by
  obtain ⟨r, he⟩ := IsAlgClosed.exists_pow_nat_eq d (by decide : 0 < (12 : ℕ))
  have hn : (r : PadicComplex p) ≠ 0 := by
    intro hz
    apply hne
    rw [← he, hz]
    norm_num
  refine ⟨Units.mk0 _ hn, he, ?_⟩
  change IsAlgebraic ℚ r
  apply IsIntegral.isAlgebraic
  apply IsIntegral.of_pow (n := 12) (by decide)
  rw [he]
  exact hd.isIntegral

theorem finiteScaling (W : WeierstrassCurve (PadicComplex p))
    (h₁ : IsAlgebraic ℚ W.a₁) (h₂ : IsAlgebraic ℚ W.a₂)
    (h₃ : IsAlgebraic ℚ W.a₃) (h₄ : IsAlgebraic ℚ W.a₄)
    (h₆ : IsAlgebraic ℚ W.a₆) (hd : IsAlgebraic ℚ W.Δ) (hne : W.Δ ≠ 0) :
    ∃ u : (PadicComplex p)ˣ, (u : PadicComplex p) ^ 12 = W.Δ ∧
      IsAlgebraic ℚ (u : PadicComplex p) ∧
      ∃ F : IntermediateField ℚ_[p] (PadicComplex p), FiniteDimensional ℚ_[p] F ∧
        W.a₁ ∈ F ∧ W.a₂ ∈ F ∧ (u : PadicComplex p) ∈ F ∧
        W.a₃ ∈ F ∧ W.a₄ ∈ F ∧ W.a₆ ∈ F := by
  obtain ⟨u, he, hu⟩ := algebraicScaling hd hne
  exact ⟨u, he, hu, finiteModel ⟨u, W.a₃, W.a₄, W.a₆⟩ h₁ h₂ hu h₃ h₄ h₆⟩

end Q484.Katz
