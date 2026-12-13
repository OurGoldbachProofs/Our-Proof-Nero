import HistoryCommon

namespace E949.External
open E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {ι α : Type} [LinearOrder α] [OrderBot α] {K : Data ι α}

noncomputable def rootMark (R : Set ι) (P : Piece ι) (i : ↥P.coords) : Option ↥R :=
  if h : i.val ∈ R then some ⟨i.val,h⟩ else none

theorem fixed_of_mark {R : Set ι} {P Q : Piece ι}
    (common : P.coords ∩ Q.coords = R) {f : ↥P.coords → ↥Q.coords}
    (same : ∀ a, rootMark R Q (f a) = rootMark R P a) :
    ∀ a, a.val ∈ Q.coords → (f a).val = a.val := by
  intro a ha
  have ar : a.val ∈ R := by rw [← common]; exact ⟨a.property,ha⟩
  have mark := same a
  unfold rootMark at mark
  rw [dite_eq_left ar] at mark
  split at mark
  · exact congrArg (Subtype.val : ↥R → ι) (Option.some.inj mark)
  · cases mark

theorem compatible_delta {I : Type*} (large : ¬ Countable I) (family : I → Piece ι)
    (valid : ∀ i, Valid K (family i)) (R : Set ι) (fin : R.Finite)
    (delta : ∀ i j, i ≠ j → (family i).coords ∩ (family j).coords = R)
    (pairing : ∀ W : Set I, ¬ W.Countable → ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧
      Clear K (family i) (family j) ∧ High K (family i) (family j)) :
    ∃ i j, i ≠ j ∧ Compatible K (family i) (family j) := by
  letI : Fintype ↥R := fin.fintype
  obtain ⟨W,largeW,iso⟩ := thin_root large (fun i => frame K (family i))
    (fun i => rootMark R (family i)) (fun i => (valid i).2.1)
  obtain ⟨i,hi,j,hj,ne,cross,high⟩ := pairing W largeW
  obtain ⟨f,send,e,mark⟩ := iso i hi j hj
  have mirror : Mirror K (family i) (family j) f send :=
    ⟨e,fixed_of_mark (delta i j ne) mark⟩
  exact ⟨i,j,ne,mirror.compatible (valid i) (valid j) cross high⟩

#print axioms compatible_delta
end E949.External
