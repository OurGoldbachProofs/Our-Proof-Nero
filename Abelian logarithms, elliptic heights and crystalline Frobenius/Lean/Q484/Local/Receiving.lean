import Q484.Local.Unscale
import Q484.Local.AnalyticSeries

namespace Q484.Local

variable {K I J : Type*} [NormedField K] [CompleteSpace K]
  [Fintype I] [DecidableEq I] [Fintype J]

/-- Lines 978–1018.  The line parameter is the dilation of a fixed
direction, so its power records total degree. Local approximation of
the scaled factors and a maximal-minor factorization are inputs. -/
theorem receiving_replacement
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (L original correction : Matrix I I K) (coeff : I → I → ℕ → K) (z : K)
    {B r δ H c P C : ℝ} (hb : 0 ≤ B) (hz : ‖z‖ ≤ r) (margin : r < δ)
    (radius : B * δ ≤ 1) (ratio : r / δ ≤ (2 : ℝ) ^ (-c))
    (hp : 0 ≤ P) (hc : 0 < c) (small : H ≤ P) (scale : 41 ≤ c * C)
    (growth : ∀ i j n, ‖coeff i j n‖ ≤ (2 : ℝ) ^ H * B ^ n)
    (chart : ∀ i j, (∑' n : ℕ, coeff i j n * z ^ n) = original i j)
    {π : K} {logp : ℝ} (hlog : 0 < logp)
    (hπ : ‖π‖ = Real.exp (-logp * Real.log 2)) (e : ℕ)
    (U U' : Matrix I J K) (V V' : Matrix J I K)
    (hu : ∀ i k, ‖U' i k‖ ≤ 1) (hv : ∀ k j, ‖(π ^ e • V) k j‖ ≤ 1)
    (du : ∀ i k, ‖(π ^ e • U) i k - U' i k‖ ≤ ‖π‖ ^ (2 * e + ⌈40 * P / logp⌉₊ + 1))
    (dv : ∀ k j, ‖(π ^ e • V) k j - V' k j‖ ≤ ‖π‖ ^ (2 * e + ⌈40 * P / logp⌉₊ + 1)) :
    let sample : Matrix I I K := Matrix.of fun i j =>
      ∑ n ∈ Finset.range (⌈C * P⌉₊ + 1), coeff i j n * z ^ n
    let lift := (π ^ e)⁻¹ • U' * ((π ^ e)⁻¹ • V')
    let E := L - original + sample * (1 - correction)
    E = U * V → Fintype.card J ≤ E.rank →
    lift.rank ≤ (L - original).rank + (1 - correction).rank ∧
    ∀ i j, ‖(L - (sample * correction + lift)) i j‖ ≤ (2 : ℝ) ^ (-40 * P) := by
  intro sample lift E factor dim
  obtain ⟨rankBound, approx⟩ :=
    unscaledLiftBounds ultra hlog hπ e E U U' V V' factor dim hu hv du dv
  constructor
  · exact rankBound.trans ((Q484.Tensor.rankSumBound _ _).trans
      (Nat.add_le_add le_rfl (Matrix.rank_mul_le_right _ _)))
  · exact degreeJetPrecision ultra L original correction lift coeff z hb hz margin
      radius ratio hp hc small scale growth chart approx

end Q484.Local
