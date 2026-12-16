import Q484.Spectral.TraceBridge
import Q484.Spectral.Error

namespace Q484.Spectral

noncomputable section
open NumberField

/-- A leg is a single occurrence of a shared index. The legs at a given
site are grouped into one basis. Labels on the same wire must agree. -/
def sharedArray {ι κ : Type*} (wire : ι → κ) (d : κ → ℕ)
    (x : ∀ i, Fin (d (wire i))) : ℝ := by
  classical
  exact if ∃ a : ∀ k, Fin (d k), ∀ i, x i = a (wire i) then 1 else 0

theorem sharedArray_one {ι κ : Type*} (wire : ι → κ) (d : κ → ℕ)
    (a : ∀ k, Fin (d k)) :
    sharedArray wire d (fun i => a (wire i)) = 1 := by
  unfold sharedArray
  exact ite_eq_left ⟨a, fun _ => rfl⟩

def frob {ι : Type*} [Fintype ι] (X : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, (X i)^2)

theorem sharedArray_frob {ι κ : Type*} [Fintype ι] [DecidableEq ι] (wire : ι → κ) (d : κ → ℕ)
    (a : ∀ k, Fin (d k)) : 1 ≤ frob (sharedArray wire d) := by
  unfold frob
  rw [Real.le_sqrt (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have h := Finset.single_le_sum (f := fun x => (sharedArray wire d x)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (fun i => a (wire i)))
  rw [sharedArray_one] at h
  exact h

/-- A weaker consequence of ATG Theorem 1.1, equation (1.1), for one
fixed product of shared indices. P denotes the pointwise supremum at
the given placement. A concrete use still has to identify the placement,
its diameter, its half-perimeter and the associated spectral family. -/
def twoErrorAt {ι : Type*} [Fintype ι] (Y : ι → ℝ)
    (P : (ι → ℝ) → ℝ) (diam delta : ℝ) : Prop :=
  ∀ (Z G : ι → ℝ) (b q : ℕ), 0 < q → Z ≠ 0 →
    (∀ i, ∃ n : ℤ, Z i = (n : ℝ) / 2 ^ b) →
    (∀ i, ∃ n : ℤ, G i = 2 ^ q * (n : ℝ)) →
    let ρ := Real.log (1 + 3 * (frob (Y - Z - G) / frob Y)) / Real.log 2 +
      (b : ℝ) / (b + (q : ℝ))
    ρ < 1 → (1 - ρ) * P Y - P Z ≤
      ρ * (diam * (Real.log (Fintype.card ι) / Real.log 2)) +
        delta * (Real.log 3 / Real.log 2)

variable {ι K : Type*} [Fintype ι] [Field K] [NumberField K]

/-- Original ATG (1.1) multiplies the entire difference by 1−ρ.
Nonnegativity of the spectral value on nonzero tensors suffices for
the weaker comparison used in §13. -/
theorem twoErrorAt_of_ATG (Y : ι → ℝ) (P : (ι → ℝ) → ℝ) (diam delta : ℝ)
    (pos : ∀ Z, Z ≠ 0 → 0 ≤ P Z)
    (atg : ∀ (Z G : ι → ℝ) (b q : ℕ), 0 < q → Z ≠ 0 →
      (∀ i, ∃ n : ℤ, Z i = (n : ℝ) / 2 ^ b) →
      (∀ i, ∃ n : ℤ, G i = 2 ^ q * (n : ℝ)) →
      let ρ := Real.log (1 + 3 * (frob (Y - Z - G) / frob Y)) / Real.log 2 +
        (b : ℝ) / (b + (q : ℝ))
      ρ < 1 → (1 - ρ) * (P Y - P Z) ≤
        ρ * (diam * (Real.log (Fintype.card ι) / Real.log 2)) +
          delta * (Real.log 3 / Real.log 2)) :
    twoErrorAt Y P diam delta := by
  intro Z G b q hq hz hZ hG ρ hρ
  have hn : 0 ≤ frob (Y - Z - G) / frob Y :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hr : 0 ≤ ρ := add_nonneg
    (div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
      (Real.log_pos (by norm_num)).le) (by positivity)
  have ha : (1 - ρ) * (P Y - P Z) ≤ _ := atg Z G b q hq hz hZ hG hρ
  exact le_trans (by linarith only [mul_nonneg hr (pos Z hz)]) ha

/-- Apply (1.1) directly to a rounded array and an arithmetic trace.
The Frobenius tolerance and the denominator separation supply the
strict threshold of the cited result. -/
theorem traceTwoError (Y : ι → ℝ) (P : (ι → ℝ) → ℝ) (diam delta : ℝ)
    (atg : twoErrorAt Y P diam delta) (i : ι) (hi : Y i = 1)
    (hy : 1 ≤ frob Y) (X : ι → K) (s : ι → Finset ℤ) (c : ι → ℤ → ℤ)
    (b q : ℕ) (hb : 0 < (b : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers K) → Subring K)
    (frac : ∀ M : Ideal (RingOfIntegers K), M.IsMaximal → ∀ r ∈ R M,
      ∃ u : RingOfIntegers K, u ∉ M ∧ ∃ y : RingOfIntegers K,
        algebraMap (RingOfIntegers K) K u * r = algebraMap (RingOfIntegers K) K y)
    (localX : ∀ j, ∀ M : Ideal (RingOfIntegers K), M.IsMaximal →
      localMultiple (2 ^ q) (R M : Set K) (X j))
    (tol D : ℝ) (hD : 0 < D) (hbig : (b : ℝ) * D ≤ q)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + D⁻¹ < 1) :
    let Z := fun j => dyadicTrunc (s j) (c j) b
    let G := fun j => (Algebra.trace ℚ K (X j) : ℝ)
    let ρ := Real.log (1 + 3 * (frob (Y - Z - G) / frob Y)) / Real.log 2 +
      (b : ℝ) / (b + (q : ℝ))
    frob (Y - Z - G) ≤ tol →
    (1 - ρ) * P Y - P Z ≤ ρ * (diam * (Real.log (Fintype.card ι) / Real.log 2)) +
      delta * (Real.log 3 / Real.log 2) := by
  intro Z G ρ herr
  have hp : 0 < frob Y := by linarith
  have hn : 0 ≤ frob (Y - Z - G) := Real.sqrt_nonneg _
  have hratio := (div_le_iff₀ hp).mpr
    (herr.trans (le_mul_of_one_le_right (hn.trans herr) hy))
  have hρ : ρ < 1 := (add_le_add (alpha_le _ _ (div_nonneg hn hp.le) hratio)
    (beta_le _ _ _ hb hD hbig)).trans_lt hsmall
  have hs : ∑ j, (Y j - (Algebra.trace ℚ K (X j) : ℝ) - Z j)^2 < 1 := by
    have h := herr.trans_lt htol
    unfold frob at h
    rw [Real.sqrt_lt (Finset.sum_nonneg fun j _ => sq_nonneg _) (by norm_num),
      one_pow] at h
    rw [sub_right_comm Y Z G] at h
    exact h
  exact atg Z G b q hq (traceRoundedNonzero Y Z X i hi q hq R frac (localX i) hs)
    (fun j => dyadicTrunc_denominator (s j) (c j) b)
    (fun j => traceFromLocalRings q (X j) R frac (localX j)) hρ

end
end Q484.Spectral
