import Q484.Rank.BostDimension
import Q484.Spread.MarkedLog

namespace Q484.Division
open Q484.Geometry Q484.Spread Q484.Rank

set_option maxHeartbeats 1200000

/-- Only the classification over the algebraic extension is needed.
The kernel dimension is unchanged by the construction of the base change. -/
theorem parameter_dimension {K : Type} [Field K]
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    {A : AbelianVariety K} (E : VectorExtension A)
    (hclass : BostDimension (baseChangeAbelian Ω A))
    (hu : (baseChangeExtension Ω E).universal)
    {n : ℕ} (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (hcΩ : (baseChangeExtension Ω E).goodParameters (changeChart Ω c)) :
    n = 2 * Module.finrank K (lieSpace A.variety A.origin) := by
  have h : n = 2 * E.degree := by
    have hdim := hclass.parameter_dimension (baseChangeExtension Ω E) hu (changeChart Ω c) hcΩ
    rw [← hclass.degree (baseChangeExtension Ω E) hu] at hdim
    exact hdim
  have hdim := extension_parameter_dimension E c hc
  omega

theorem parameter_dimension_pos {K : Type} [Field K]
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    {A : AbelianVariety K} (E : VectorExtension A)
    (hclass : BostDimension (baseChangeAbelian Ω A))
    (hu : (baseChangeExtension Ω E).universal)
    {n : ℕ} [Nonempty (Fin n)] (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (hcΩ : (baseChangeExtension Ω E).goodParameters (changeChart Ω c)) :
    n = 2 * Module.finrank K (lieSpace A.variety A.origin) ∧
      0 < Module.finrank K (lieSpace A.variety A.origin) := by
  have h := parameter_dimension Ω E hclass hu c hc hcΩ
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  exact ⟨h, by omega⟩

end Q484.Division
