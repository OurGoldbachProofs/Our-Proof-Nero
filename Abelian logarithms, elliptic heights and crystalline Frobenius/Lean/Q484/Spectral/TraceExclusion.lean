import Q484.Spectral.Identity
import Q484.Spectral.Geometry

namespace Q484.Spectral
open NumberField

/-- Numerical exclusion on the full array of t copies of the identity.
The interpolation upper bound and the planar spectral theorem are
separate inputs. The error norm, trace and dimensions are those of the
actual array, including entries outside its support. -/
theorem identityTraceExclusion {K : Type*} [Field K] [NumberField K]
    (s d t : ℕ) (hd : 0 < d) (P : (ChainEntries s d t → ℝ) → ℝ)
    (diam delta U γ overhead : ℝ)
    (atg : twoErrorAt (identityPower s d t) P diam delta)
    (X : ChainEntries s d t → K) (support : ChainEntries s d t → Finset ℤ)
    (c : ChainEntries s d t → ℤ → ℤ)
    (b q : ℕ) (hb : 0 < (b : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers K) → Subring K)
    (frac : ∀ M : Ideal (RingOfIntegers K), M.IsMaximal → ∀ r ∈ R M,
      ∃ u : RingOfIntegers K, u ∉ M ∧ ∃ y : RingOfIntegers K,
        algebraMap (RingOfIntegers K) K u * r = algebraMap (RingOfIntegers K) K y)
    (localX : ∀ j, ∀ M : Ideal (RingOfIntegers K), M.IsMaximal →
      localMultiple (2 ^ q) (R M : Set K) (X j))
    (tol D : ℝ) (hD : 0 < D) (hbig : (b : ℝ) * D ≤ q)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + D⁻¹ < 1)
    (hu : 1 ≤ U) (ht : U ^ 100 ≤ t)
    (hg : γ = (Real.sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < U ^ 60 / 4) :
    let Y := identityPower s d t
    let Z := fun j => dyadicTrunc (support j) (c j) b
    let G := fun j => (Algebra.trace ℚ K (X j) : ℝ)
    let A := diam * (t * (3 * (s : ℝ) + 2 * (Real.log d / Real.log 2)))
    frob (Y - Z - G) ≤ tol →
    P Z ≤ P Y - t * γ / 2 + overhead →
    0 ≤ P Y + A → ((3 / Real.log 2) * tol + D⁻¹) * (P Y + A) ≤ 1 → False := by
  intro Y Z G A herr upper size small
  let i : ChainEntries s d t := fun _ => (fun _ _ => 0, fun _ => ⟨0, hd⟩)
  have hi : Y i = 1 := (identityPower_slice s d t i).mpr fun _ => ⟨rfl,rfl,rfl⟩
  have hy : 1 ≤ frob Y := identityPower_frob s d t hd
  have h := traceTwoError Y P diam delta atg i hi hy X support c b q hb hq
    R frac localX tol D hD hbig htol hsmall herr
  rw [log_chainEntries s d t hd] at h
  have hn : 0 ≤ frob (Y - Z - G) := Real.sqrt_nonneg _
  have hp : 0 < frob Y := lt_of_lt_of_le zero_lt_one hy
  have hratio := (div_le_iff₀ hp).mpr
    (herr.trans (le_mul_of_one_le_right (hn.trans herr) hy))
  exact pathObstruction U (P Y) (P Z) _ A _ overhead t γ _ hu ht hg upper h size
    (add_le_add (alpha_le _ _ (div_nonneg hn hp.le) hratio)
      (beta_le _ _ _ hb hD hbig)) small budget

end Q484.Spectral
