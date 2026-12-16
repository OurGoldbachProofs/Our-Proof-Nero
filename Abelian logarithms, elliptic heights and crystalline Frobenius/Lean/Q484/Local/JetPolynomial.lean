import Q484.Local.JetPrecision
import Q484.Local.ShiftDegree

namespace Q484.Local
open MvPolynomial
noncomputable section

variable {V I F : Type*} [Field F]
  (keep : Finset (V →₀ ℕ)) (J : ℕ)
  (jet : I → I → (V →₀ ℕ) → MvPolynomial V F)

/-- Final jet coefficients remain polynomials until evaluation. Each
jet slot contributes at most two parameter factors (lines 980–998). -/
def jetPolynomial : Matrix I I (MvPolynomial V F) :=
  Matrix.of fun i j => ∑ a ∈ keep, jet i j a * monomial a (1 : F)

theorem jetPolynomial_degree (A : ℕ)
    (hk : ∀ a ∈ keep, (∑ k ∈ a.support, a k) ≤ A)
    (hj : ∀ i j a, a ∈ keep → (jet i j a).totalDegree ≤ 2 * (J - 1)) (i j : I) :
    (jetPolynomial keep jet i j).totalDegree ≤ A + 2 * (J - 1) := by
  simp only [jetPolynomial, Matrix.of_apply]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro a ha
  apply (totalDegree_mul _ _).trans
  rw [add_comm A]
  exact Nat.add_le_add (hj i j a ha) ((totalDegree_monomial_le a (1 : F)).trans (hk a ha))

/-- The inner polynomial uses only the two remaining slots of the
finite expansion. The outer support is the same one used for precision. -/
theorem expandedJetPolynomial_degree {W : Type*} (A : ℕ)
    (terms : W → (V →₀ ℕ) → I → I → Finset ((V →₀ ℕ) × (V →₀ ℕ) × (V →₀ ℕ)))
    (coeff : W → (V →₀ ℕ) → I → I → ((V →₀ ℕ) × (V →₀ ℕ) × (V →₀ ℕ)) → F)
    (w : W) (hk : ∀ a ∈ keep, (∑ k ∈ a.support, a k) ≤ A) (i j : I) :
    (jetPolynomial keep (fun i j a => truncatedShift 0 J terms coeff w a i j) i j).totalDegree ≤
      A + 2 * (J - 1) := by
  apply jetPolynomial_degree keep J _ A hk
  intro r s a _
  simpa only [zero_add] using truncatedShift_degree 0 J terms coeff w a r s
theorem jetPolynomial_eval (z : V → F) :
    (jetPolynomial keep jet).map (eval z) =
      Matrix.of fun i j => ∑ a ∈ keep,
        eval z (jet i j a) * ∏ k ∈ a.support, z k ^ a k := by
  ext i j
  simp only [jetPolynomial, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
    eval_monomial, one_mul, Finsupp.prod]

end
variable {K ι σ : Type*} [NormedField K] [Fintype ι] [DecidableEq ι]

/-- Lines 980–1018 with the Taylor order fixed before choosing a row.
The analytic inputs are uniform bounds on the jet coefficients and
convergence to the original chart. -/
theorem jetPolynomial_precision
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (L original correction lift : Matrix ι ι K)
    (polys : ι → ι → (σ →₀ ℕ) → MvPolynomial σ K) (z : σ → K)
    {r δ H c P C : ℝ} (hr : 0 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r) (margin : r < δ)
    (ratio : r / δ ≤ (2 : ℝ) ^ (-c)) (hp : 0 ≤ P) (hc : 0 < c)
    (small : H ≤ P) (scale : 41 ≤ c * C)
    (keep : Finset (σ →₀ ℕ))
    (trunc : ∀ a : σ →₀ ℕ, (∑ k ∈ a.support, a k) ≤ ⌈C * P⌉₊ → a ∈ keep)
    (gauss : ∀ i j a, ‖eval z (polys i j a)‖ * δ ^ (∑ k ∈ a.support, a k) ≤ (2 : ℝ) ^ H)
    (series : ∀ i j, HasSum (fun a => eval z (polys i j a) *
      ∏ k ∈ a.support, z k ^ a k) (original i j)) :
    let sample : Matrix ι ι K := (jetPolynomial keep polys).map (eval z)
    (∀ i j, ‖(L - original + sample * (1 - correction) - lift) i j‖ ≤
      (2 : ℝ) ^ (-40 * P)) →
    ∀ i j, ‖(L - (sample * correction + lift)) i j‖ ≤ (2 : ℝ) ^ (-40 * P) := by
  rw [jetPolynomial_eval]
  exact corrected_jet_precision ultra L original correction lift
    (fun i j a => eval z (polys i j a)) z hr hz margin ratio hp hc small scale keep trunc gauss series
end Q484.Local


