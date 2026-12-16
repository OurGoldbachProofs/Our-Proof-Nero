import Q484.Smooth.GlobalPattern
import Q484.Smooth.PhaseScalar
import Q484.Smooth.MultiJetSymbol
import Q484.Corners.Scalar

namespace Q484.Smooth
open Q484.Compression Q484.Corners MvPolynomial
noncomputable section
variable {α β σ K : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] {d N : ℕ} [NeZero N]
    (τ : K →+* ℂ) (v : ↥(allSelections α (β × Fin d)) → σ → K)

def globalDirection (z : α × β → Fin d → ℂ) : σ → ℂ :=
  ∑ c : ↥(allSelections α (β × Fin d)),
    (∏ i ∈ c.val, z (i.1,i.2.1) i.2.2) • (fun j => τ (v c j))

theorem globalDirection_word (z : α × β → Fin d → ℂ) :
    globalDirection τ v z = ∑ c : ↥(allSelections α (β × Fin d)),
      (∏ r, ((multiJetWord pattern c r).map (z r)).prod) • (fun j => τ (v c j)) := by
  unfold globalDirection
  exact Finset.sum_congr rfl fun c _ => by rw [multiJetWord_prod, pattern_prod]

theorem globalDirection_phase (E : Matrix ↥(allSelections α (β × Fin d)) σ ℂ)
    (hv : ∀ c j, τ (v c j) = E c j) (z : α × β → Fin d → ℂ) :
    phaseLinear (globalDirection τ v z) =
      phase (allSelections α (β × Fin d)) (rowForm E) (fun i => z (i.1,i.2.1) i.2.2) := by
  simp only [phaseLinear, globalDirection, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hv, phase, rowForm, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

def globalResidue (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (y : α × β → Fin d → ZMod N) : ZMod N :=
  ∑ c : ↥(allSelections α (β × Fin d)), (∏ i ∈ c.val, y (i.1,i.2.1) i.2.2) * l c

def globalSymbol (ζ : K) (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (z : α × β → Fin d → ℂ) (y : α × β → Fin d → ZMod N) : ℂ × (σ → ℂ) :=
  (Complex.log (τ (ζ ^ (globalResidue l y).val)), globalDirection τ v z)

theorem globalSymbol_exp (ζ : K) (hζ : ζ ^ N = 1) (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (z : α × β → Fin d → ℂ) (y : α × β → Fin d → ZMod N) :
    Complex.exp (globalSymbol τ v ζ l z y).1 = τ (ζ ^ (globalResidue l y).val) := by
  have hn : ζ ≠ 0 := by
    intro e
    rw [e, zero_pow (NeZero.ne N)] at hζ
    exact zero_ne_one hζ
  exact Complex.exp_log ((map_ne_zero τ).mpr (pow_ne_zero _ hn))

theorem globalSymbol_matrix (full : Finset σ) (m L : ℕ)
    (E : Matrix ↥(allSelections α (β × Fin d)) σ ℂ) (hv : ∀ c j, τ (v c j) = E c j)
    (ζ : K) (hζ : ζ ^ N = 1) (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (z : α × β → Fin d → ℂ) (y : α × β → Fin d → ZMod N) :
    phaseAction full m L (globalSymbol τ v ζ l z y) =
    retainedMatrix full m L (polyMul (phaseCoupling (L + full.card * (m-1))
      (fun k => τ (ζ ^ (globalResidue l y).val) * expWeight k)
      (phase (allSelections α (β × Fin d)) (rowForm E) (fun i => z (i.1,i.2.1) i.2.2)))) := by
  rw [phaseAction_scalar, globalSymbol_exp τ v ζ hζ]
  simp only [globalSymbol, globalDirection_phase τ v E hv]

end
end Q484.Smooth

