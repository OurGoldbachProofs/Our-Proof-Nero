import Q484.Perimeter.Assemble
import Q484.Perimeter.ScalarMonotone
import Q484.Perimeter.ScalarTriangleNetwork
import Q484.Perimeter.ScalarReaderCompare

import Q484.Perimeter.Scalar
import Q484.Spectral.HalfPerimeter

namespace Q484.Perimeter.Scalar
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
open Q484.Spectral (cartesianLength)

variable {Δ : Set (ℝ × ℝ) → ℝ} (G : WholePlane 𝕜 Δ) (diag : G.diagonals)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
include diag pos pair

theorem triangle_from_diagonals (a b x : ℝ × ℝ) :
    2 * Δ {a,b,x} ≤ cartesianLength a b + cartesianLength a x + cartesianLength b x := by
  by_cases hab : a = b
  · subst b
    rw [Set.insert_eq_of_mem (show a ∈ ({a,x} : Set (ℝ × ℝ)) from Set.mem_insert _ _),
      pair, show cartesianLength a a = 0 by simp [cartesianLength]]
    linarith
  by_cases hax : a = x
  · subst x
    have h : ({a,b,a} : Set (ℝ × ℝ)) = {a,b} := by ext; simp; tauto
    have e : cartesianLength b a = cartesianLength a b := by
      unfold cartesianLength
      apply congrArg Real.sqrt
      ring
    rw [h, pair, e, show cartesianLength a a = 0 by simp [cartesianLength]]
    linarith
  by_cases hbx : b = x
  · subst x
    rw [Set.insert_eq_of_mem (Set.mem_singleton b), pair,
      show cartesianLength b b = 0 by simp [cartesianLength]]
    linarith
  have hp := pos {a,b,x} (by simp) ⟨a,by simp,b,by simp,hab⟩
  apply triangle_price_le hp.le
  · unfold cartesianLength
    positivity
  intro n m hn hm h
  simpa only [pair] using triangle_compare G diag hab hax hbx hp n m hn hm h

/-- Appendix B.2. Whole-plane spectral systems with the shared-index
law and Euclidean pair prices determine every finite nonempty price.
Only nontrivial finite placements need positive scale. -/
theorem perimeter_from_diagonals : ExternalFlatPrice Δ := by
  classical
  let price := fun s : Set (ℝ × ℝ) => if s.Nonempty then Δ s else 0
  have good {s : Set (ℝ × ℝ)} (hn : s.Nonempty) : price s = Δ s := ite_eq_left hn
  have mono : ∀ {s t : Set (ℝ × ℝ)}, s.Finite → t.Finite → s ⊆ t → price s ≤ price t := by
    intro s t _ ht h
    rcases s.eq_empty_or_nonempty with rfl | hn
    · rcases t.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
      · exact le_rfl
      have hz : Δ {a} = 0 := by simpa [cartesianLength] using pair a a
      rw [good ⟨a,ha⟩, show price ∅ = 0 by simp [price], ← hz]
      exact price_mono G diag pos ht (Set.singleton_nonempty _) (Set.singleton_subset_iff.mpr ha)
    · rw [good hn, good (hn.mono h)]
      exact price_mono G diag pos ht hn h
  have bound : ExternalFlatPrice price := by
    apply flat_of_finite_tests mono
    · intro a b
      rw [good (Set.insert_nonempty _ _), pair]
    · intro a b x
      rw [good (Set.insert_nonempty _ _)]
      exact triangle_from_diagonals G diag pos pair a b x
    · intro s a b x hs ha hb hab hx m q hm hq
      rw [good (Set.insert_nonempty x s), good (show s.Nonempty from ⟨a,ha⟩),
        good (Set.insert_nonempty a _)]
      exact reader_compare G diag pos pair hs ha hb hab hx m q hm hq
  intro s hs hn
  exact (good hn).symm.trans (bound s hs hn)

end Q484.Perimeter.Scalar

