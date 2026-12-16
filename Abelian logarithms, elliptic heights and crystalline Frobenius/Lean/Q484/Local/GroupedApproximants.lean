import Q484.Local.MarkedBudget
import Q484.Local.CommonApproximant
import Q484.Local.ReceivingApprox
import Q484.Local.GroupFactorial

namespace Q484.Local
open NumberField IsDedekindDomain
open scoped NumberField

variable {F W G : Type} [Field F] [NumberField F]

/-- All interpolation blocks are chosen in the same field.  Only the
largest block length enters the denominator at a receiving place. -/
theorem groupedApproximants (fw : fullBallApproximation F)
    (K : W → Type) [∀ w, NormedField (K w)] [∀ w, Algebra F (K w)]
    (prime : W → HeightOneSpectrum (𝓞 F))
    (compat : ∀ w (x : F), ‖algebraMap F (K w) x‖ ≤ 1 → (prime w).valuation F x ≤ 1)
    (ultra : ∀ w (x y : K w), ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (t : G → ℕ) (T B c : ℕ) (ht : ∀ g, t g ≤ T)
    (r : G → Finset (FinitePlace F))
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (Mf : G → FinitePlace F → ℝ) (Ma : G → InfinitePlace F → ℝ)
    (f : ∀ g, Fin (t g) → FinitePlace F → ℝ) (a : ∀ g, Fin (t g) → InfinitePlace F → ℝ)
    (H R : ℝ) (hh : 0 ≤ H)
    (hc : ∀ g l, (bad g l).card ≤ c)
    (hs : ∀ g l, l ∉ r g → bad g l = ∅)
    (htwo : ∀ g (l : FinitePlace F), l ∉ r g → l ((2 : F)^B) = 1)
    (hone : ∀ g l, l ∉ r g → Mf g l = 1)
    (hval : ∀ g (l : FinitePlace F), l ∈ r g → ∃ x : F, x ≠ 0 ∧ l x = Mf g l)
    (hm : ∀ g l, 1 ≤ Mf g l) (hm' : ∀ g l, 0 < Ma g l)
    (hf : ∀ g l, l ∈ r g → Real.log (Mf g l) ≤ ∑ i, f g i l)
    (ha : ∀ g l, Real.log (Ma g l) ≤ ∑ i, a g i l)
    (hrow : ∀ g i, coefficientCost (r g) (f g i) (a g i) ≤ H)
    (hb : ballThreshold F + T * H ≤ B * Real.log 2)
    (hd : ∀ w, ‖algebraMap F (K w) ((T.factorial : F)^c * (2 : F)^B)‖⁻¹ ≤ R) :
    ∃ U : ∀ g, Matrix (Fin c) (Fin (t g)) F,
      (∀ g (l : FinitePlace F) h j, l (rowLagrange (rowNode F) (bad g l) c h j - U g h j) ≤
        (l ((2 : F)^B))⁻¹ / Mf g l) ∧
      (∀ g (l : InfinitePlace F) h j, ‖rowLagrange (rowNode ℂ) (bad' g l) c h j -
        l.embedding (U g h j)‖ ≤ (Ma g l)⁻¹) ∧
      ∀ w g i j, ‖algebraMap F (K w) (U g i j)‖ ≤ R := by
  have chooseOne (g : G) := commonApproximant fw (r g) (bad g) (bad' g) (Mf g) (Ma g) B c
    (hs g) (fun l hl => by rw [htwo g l hl, hone g l hl, inv_one, div_one])
    (hval g) (hm' g)
    (markedRadiusBudget (r g) (Mf g) (Ma g) B (t g * H) (fun l => zero_lt_one.trans_le (hm g l))
      (htwo g) (markedRowCost (r g) (f g) (a g) (Mf g) (Ma g) H (hf g) (ha g) (hrow g))
      ((add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht g)) hh) _).trans hb))
  choose U hfin hinf using chooseOne
  refine ⟨U, hfin, hinf, ?_⟩
  intro w g
  exact receiving_approx_bound K prime compat (U g) (bad g) (Mf g) B (hc g) (hfin g)
    R (hm g) (fun v => (receiving_group_denominator (algebraMap F (K v)) (ultra v)
      (ht g) c B).trans (hd v)) w

end Q484.Local
