import Q484.Quant.Denom
import Q484.Quant.AnchorGrid
import Q484.Quant.Node
import Q484.Main.Orbit

namespace Q484.Quant
open Filter Q484.Main Q484.Readout Q484.Stopping MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Choose the finite anchor set and a norm constant before the polynomial.
The same coefficients represent the readout at every completion. -/
theorem prepare_readout (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    ∃ (anchors : Finset (ι → ℤ)) (D : ℕ) (B : ℝ), 0 < D ∧ 0 ≤ B ∧
    ∀ f : MvPolynomial ι ℤ, f ≠ 0 → f.totalDegree ≤ r →
      ∃ a ∈ anchors, eval a f ≠ 0 ∧
        (∀ p : ℕ, p.Prime → (padicNorm p ((eval a f : ℤ) : ℚ) : ℝ)⁻¹ ≤
          ((r : ℝ) + 1) ^ Fintype.card ι * (r : ℝ) ^ r * coeffHeight f) ∧
        ∃ c : (Fin (Fintype.card ι * r) → Letter ι) → ℤ,
          ‖(integralForm ℂ c).toContinuousLinearMap‖ ≤ B * coeffHeight f ∧
          ∀ (K : Type) [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
            (τ : K) (U : Matrix ι ι K) (z : ι → K),
            integralForm K c (pureCoordinates _ (periodVector τ U z)) =
              (D : K) * U.det ^ r * aeval z (MvPolynomial.map (algebraMap ℤ ℚ) f) := by
  classical
  obtain ⟨D,hD,B,hB,hread⟩ := integral_readout_bound ι r
  let cast : (ι → Fin (r + 1)) → (ι → ℤ) := fun x i => (x i).val
  refine ⟨Finset.univ.image cast,D,B,hD,hB,?_⟩
  intro f hf hr
  obtain ⟨a,ha,hfa,_,hp⟩ := anchorGrid f hr hf
  refine ⟨fun i => (a i : ℤ),
    Finset.mem_image.mpr ⟨fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩,Finset.mem_univ _,rfl⟩,
    hfa,hp,hread f _ (le_trans (by norm_num : (0:ℝ) ≤ 2) (coeffHeight_min f)) hr ?_⟩
  intro m _
  rw [Int.norm_eq_abs]
  simpa using coeffHeight_bound f m

end Q484.Quant
