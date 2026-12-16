import Q484.Curve.Order
import Q484.Curve.Finite

namespace Q484.Curve

open Module

/-- The first nonzero degree in the ideal in the formal local parameter. -/
def ExactSeriesOrder {L : Type*} [Field L] (I : Ideal (PowerSeries L)) (n : ℕ) : Prop :=
  I ≤ vanishingSeries L n ∧ ¬ I ≤ vanishingSeries L (n + 1)

variable {K E L F : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [Field L] [AddCommGroup F] [Module L F]
  [FiniteDimensional L F]

/-- §12, lines 4316–4346. Apply at each embedding, with the additive map
on tangent vectors induced by that embedding. The two rank tests express
the comparison for algebraic vectors. The differential order is taken
over the algebraic field. The divisor support can omit simple zeros.
The section bound and Clifford inequality are geometric inputs. -/
theorem algebraic_ideal_orders {X ι : Type*}
    (V : Submodule K E) (W : Submodule L F) (embed : E →+ F)
    (columns : ι → Submodule K E) (boundRank : ∀ i, finrank K (columns i) ≤ finrank L W)
    (fixedSpace : V = ⨅ i, ⨅ (_ : finrank K (columns i) = finrank L W), columns i)
    (rankTest : ∀ v : E,
      finrank L (W ⊔ Submodule.span L {embed v} : Submodule L F) ≤ finrank L W ↔
      ∀ i, finrank K (columns i ⊔ Submodule.span K {v} : Submodule K E) ≤ finrank L W)
    (points support : Finset X) (c : X → ℕ → E) (multiplicity : X → ℕ)
    (constant : ∀ x ∈ points, c x 0 = 0)
    (differentials : ∀ x ∈ points,
      HasAnnihilatorOrder V (differentialCoeffs (c x)) (multiplicity x))
    (outside : ∀ x ∉ support, multiplicity x = 0)
    (genus sections : ℕ) (dimension : finrank K E - finrank K V ≤ sections)
    (clifford : 2 * sections + ∑ x ∈ support, multiplicity x ≤ 2 * genus) :
    (∀ x ∈ points, ExactSeriesOrder (annihilatorIdeal W (embed ∘ c x))
      (multiplicity x + 1)) ∧
    (∑ x ∈ points, ((multiplicity x + 1) - 1)) ≤
      2 * genus - 2 * (finrank K E - finrank K V) ∧
    (genus = finrank K E → V = ⊥ → ∀ x ∈ points,
      ExactSeriesOrder (annihilatorIdeal W (embed ∘ c x)) 1) := by
  classical
  have compare (v : E) : embed v ∈ W ↔ v ∈ V := by
    rw [← augmented_le_iff, rankTest, maximal_columns_test columns v _ boundRank, fixedSpace]
    simp only [Submodule.mem_iInf]
  have localOrder (x : X) (hx : x ∈ points) :
      ExactSeriesOrder (annihilatorIdeal W (embed ∘ c x)) (multiplicity x + 1) := by
    apply annihilator_ideal_order
    exact integral_order_of_differential V W (c x) (embed ∘ c x)
      (by simp only [Function.comp_apply, constant x hx, map_zero])
      (fun i => compare (c x i)) (differentials x hx)
  have enlarged : ∑ x ∈ points ∪ support, multiplicity x =
      ∑ x ∈ support, multiplicity x := by
    symm
    exact Finset.sum_subset Finset.subset_union_right (fun x _ hx => outside x hx)
  have bound := total_order_excess points (points ∪ support) Finset.subset_union_left
    (fun x => multiplicity x + 1) multiplicity (fun _ _ => rfl)
    genus (finrank K E) (finrank K V) sections dimension (by rw [enlarged]; exact clifford)
  refine ⟨localOrder, bound, ?_⟩
  intro hgenus hV x hx
  have single : multiplicity x + 1 - 1 ≤ ∑ y ∈ points, (multiplicity y + 1 - 1) :=
    Finset.single_le_sum (f := fun y => multiplicity y + 1 - 1)
      (fun _ _ => Nat.zero_le _) hx
  have hv : finrank K V = 0 := by rw [hV]; simp
  have hzero : multiplicity x = 0 := by omega
  simpa only [hzero, zero_add] using localOrder x hx

end Q484.Curve
