import Q484.Spectral.Identity
import Q484.Spectral.Dyadic
import Q484.Spectral.Integration
import Q484.Criterion.ModelData

namespace Q484.TraceFull
open Q484.Spectral Q484.Criterion

/-- Lines 4900–4927. The trace is supplied entrywise after divisibility
has been established. The external comparison is ATG Theorem 1.1. -/
theorem directContradiction {s d t : ℕ} (hd : 0 < d)
    (Z G : ChainEntries s d t → ℝ) (m q : ℕ) (hm : 0 < (m : ℝ)) (hq : 0 < q)
    (hZ : ∀ i, ∃ n : ℤ, Z i = (n : ℝ) / 2 ^ m)
    (hG : ∀ i, ∃ n : ℤ, G i = 2 ^ q * (n : ℝ))
    (P : (ChainEntries s d t → ℝ) → ℝ) (diam delta : ℝ)
    (cmp : twoErrorAt (identityPower s d t) P diam delta)
    (base γ : ℝ)
    (hsaved : base + t * γ / 2 ≤ P (identityPower s d t))
    (overhead tol Dhalf : ℝ) (hD : 0 < Dhalf)
    (hq' : m * Dhalf ≤ q)
    (models : Nonempty (ModelData (ChainEntries s d t) Z (P Z)
      base overhead))
    (herr : frob (identityPower s d t - Z - G) ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ P (identityPower s d t) +
      diam * (Real.log (Fintype.card (ChainEntries s d t)) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) * (P (identityPower s d t) +
      diam * (Real.log (Fintype.card (ChainEntries s d t)) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2) :
    False := by
  let x : ChainEntries s d t := fun _ => (fun _ _ => 0, fun _ => ⟨0, hd⟩)
  have hx : identityPower s d t x = 1 :=
    (identityPower_slice _ _ _ x).mpr fun _ => ⟨rfl, rfl, rfl⟩
  have hnz : Z ≠ 0 := by
    refine rounded_ne_zero (identityPower s d t) G Z x hx q hq (hG x) ?_
    have h : frob (identityPower s d t - Z - G) < 1 := herr.trans_lt htol
    unfold frob at h
    rw [Real.sqrt_lt (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num),
      one_pow, sub_right_comm (identityPower s d t) Z G] at h
    have bound := lt_of_le_of_lt
      (Finset.single_le_sum (f := fun j => (identityPower s d t j - G j - Z j)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x)) h
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hy := identityPower_frob s d t hd
  have hp := lt_of_lt_of_le zero_lt_one hy
  have hn : 0 ≤ frob (identityPower s d t - Z - G) := Real.sqrt_nonneg _
  have he := (div_le_iff₀ hp).mpr (herr.trans (le_mul_of_one_le_right (hn.trans herr) hy))
  have err := add_le_add (alpha_le _ _ (div_nonneg hn hp.le) he) (beta_le _ _ _ hm hD hq')
  have hatg := cmp Z G m q hq hnz hZ hG (err.trans_lt hsmall)
  refine obstructionOfBounds (P (identityPower s d t)) (P Z) _
    (diam * (Real.log (Fintype.card (ChainEntries s d t)) / Real.log 2))
    (delta * (Real.log 3 / Real.log 2)) overhead t γ _ ?_ hatg size err small budget
  linarith only [(Classical.choice models).bound, hsaved]

end Q484.TraceFull
