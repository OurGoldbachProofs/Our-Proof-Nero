import Q473Plus.Lie.ColumnBasis
import Q473Plus.Lie.ColumnFrame
import Q473Plus.Lie.OrderStable

namespace Q473Plus.Lie.Nearby
open Matrix
variable {V F I D : Type} [CommRing V] [IsDomain V] [IsPrincipalIdealRing V]
  [Field F] [Algebra V F] [IsFractionRing V F] [Fintype D] [DecidableEq D]

theorem stable_trace (Z : Submodule V (D → F)) (fg : Z.FG)
    (full : ∀ i, Pi.single i (1 : F) ∈ Z) (A : Matrix D D F)
    (stable : ∀ w ∈ Z, A *ᵥ w ∈ Z) :
    IsLocalization.IsInteger V (Matrix.trace A) := by
  obtain ⟨m,b,li,sp⟩ := column_basis Z fg
  obtain ⟨_,P,Q,hqp,hpq,hsp,_⟩ := column_frame Z b sp li full
  have coord (w : D → F) (hw : w ∈ Z) (k : D) :
      ∃ a : V, algebraMap V F a = (P *ᵥ w) k := by
    rw [hsp] at hw
    induction hw using Submodule.span_induction with
    | mem w h =>
      obtain ⟨j,rfl⟩ := h
      refine ⟨if k = j then 1 else 0,?_⟩
      change _ = (P * Q) k j
      rw [hpq,Matrix.one_apply]
      split <;> simp
    | zero => exact ⟨0,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨s,hs⟩ := ha
      obtain ⟨t,ht⟩ := hb
      exact ⟨s+t,by rw [map_add,hs,ht,Matrix.mulVec_add,Pi.add_apply]⟩
    | smul a z _ h =>
      obtain ⟨s,hs⟩ := h
      refine ⟨a*s,?_⟩
      rw [map_mul,hs,Matrix.mulVec_smul]
      exact (Algebra.smul_def a ((P *ᵥ z) k)).symm
  have diag (j : D) : ∃ a : V, algebraMap V F a = (P * (A * Q)) j j := by
    have hj : (fun k => Q k j) ∈ Z := by
      rw [hsp]
      exact Submodule.subset_span (Set.mem_range_self j)
    exact coord _ (stable _ hj) j
  choose a ha using diag
  have tr : Matrix.trace (P * (A * Q)) = Matrix.trace A := by
    rw [Matrix.trace_mul_comm,Matrix.mul_assoc,hqp,mul_one]
  refine ⟨∑ j, a j,?_⟩
  rw [map_sum,← tr,Matrix.trace]
  exact Finset.sum_congr rfl fun j _ => ha j

theorem order_trace [Finite I] (y : I → Matrix D D F)
    (one : (1 : Matrix D D F) ∈ Submodule.span V (Set.range y))
    (closed : ∀ A ∈ Submodule.span V (Set.range y), ∀ B ∈ Submodule.span V (Set.range y),
      A * B ∈ Submodule.span V (Set.range y)) (i j : I) :
    IsLocalization.IsInteger V (Matrix.trace (y i * y j)) := by
  apply stable_trace (columnLattice V y) (column_fg y) (standard_mem y one)
  intro w hw
  exact column_stable y closed (closed _ (Submodule.subset_span (Set.mem_range_self i))
    _ (Submodule.subset_span (Set.mem_range_self j))) hw

end Q473Plus.Lie.Nearby
