import HistoryCommon

namespace E949.External
open E949.Restriction E949.Restriction.Padding E949.History E949.Ranked
open scoped Classical
variable {ι α : Type} [LinearOrder α] [OrderBot α] {P Q : Piece ι}
    {K : Data ι α} {f : ↥P.coords → ↥Q.coords}
    {send : (↥P.coords → ℚ) → (↥Q.coords → ℚ)}

def Tall (K : Data ι α) (P Q : Piece ι) : Prop :=
  ∀ i ∈ P.coords \ Q.coords, ∀ j ∈ Q.coords \ P.coords,
    ∀ k ∈ P.coords ∪ Q.coords, K.ht k ≤ K.pair i j

def Below (X : Frame α) (U : Set (X.coord → ℚ)) (i : X.coord) : Prop :=
  rank X.ht X.pair (active U) < X.ht i

noncomputable def offsetRank (X : Frame α) (U : Set (X.coord → ℚ)) : α :=
  rank X.ht X.pair (active U)

theorem below_image {X Y : Frame α} {l : X.coord → Y.coord}
    {left : (X.coord → ℚ) → (Y.coord → ℚ)}
    (branch : Branch X Y Set.univ l) (lab : Relabels l left)
    {U : Set (X.coord → ℚ)} {i : X.coord} (low : Below X U i) :
    offsetRank Y (left '' U) < Y.ht (l i) := by
  unfold offsetRank
  rw [lab.active_image]
  exact (branch.comparison _ (Set.mem_univ _) _ (fun k _ => Set.mem_univ k)).mp low

theorem Tall.high (t : Tall K P Q) : High K P Q :=
  fun i hi j hj k hk => t i hi j hj k (Or.inl hk.1)

theorem Mirror.copy_second (m : Mirror K P Q f send)
    (clear : Clear K P Q) (tall : Tall K P Q)
    (same : ∀ i : ↥P.coords, K.ht i.val = K.ht (f i).val)
    {U : Set (↥P.coords → ℚ)}
    (low : ∀ i : ↥P.coords, i.val ∉ Q.coords → Below (frame K P) U i) :
    CopyTable Set.univ (inL P Q) (inR P Q ∘ f) (frame K (combine P Q)).ht
      (frame K (combine P Q)).pair (frame K (combine P Q)).closure True
      (offsetRank (frame K (combine P Q)) (pad P (combine P Q) '' U)) := by
  have old := m.copy clear tall.high
  refine ⟨old.left,old.right,old.overlap,old.avoid,?_,?_,?_⟩
  · intro i hi j hj k _ _
    have hl : i.val ∉ Q.coords := fun h => hi.2 (Subtype.ext (m.fixed i h).symm)
    have hr : (f j).val ∉ P.coords := fun h => hj.2 (Subtype.ext (m.back j h).symm)
    have h := tall _ ⟨i.property,hl⟩ _ ⟨(f j).property,hr⟩
    exact ⟨h _ (Or.inl k.property),h _ (Or.inr (f k).property)⟩
  · exact fun _ i _ => same i
  · intro _ i _ bound
    by_cases hi : i.val ∈ Q.coords
    · exact Subtype.ext (m.fixed i hi).symm
    have sub : P.coords ⊆ (combine P Q).coords := Set.subset_union_left
    exact False.elim ((not_le_of_gt (below_image (inc_branch K sub) (labels sub) (low i hi))) bound)

def attachPair (T : Piece ι) (z : ι → ℚ) : Piece ι :=
  { T with spectrum := T.spectrum ∪ {z,-z} }

theorem pad_supported (sub : P.coords ⊆ Q.coords) (v : ι → ℚ)
    (hv : Supported P.coords v) :
    pad P Q (pull Subtype.val v) = pull Subtype.val v := by
  funext i
  unfold pad
  split
  · rfl
  · rename_i outside
    exact (hv i.val outside).symm

theorem carry_pair {T : Piece ι} {z : ι → ℚ} (c : Carried T.coords T.spectrum)
    (hz : Supported T.coords z) : Carried (attachPair T z).coords (attachPair T z).spectrum := by
  rintro v (h|h)
  · exact c v h
  · have pair : v = z ∨ v = -z := h
    rcases pair with rfl|rfl
    · exact hz
    · intro i hi
      exact (Pi.neg_apply _ _).trans (by rw [hz i hi,neg_zero])

theorem attach_extends {T : Piece ι} (old : Extends T P) {z : ι → ℚ}
    (outside : ¬ Supported P.coords z) : Extends (attachPair T z) P := by
  refine ⟨old.1,?_⟩
  intro v hv
  rw [← old.2 v hv]
  constructor
  · rintro (h|h)
    · exact h
    · have pair : v = z ∨ v = -z := h
      rcases pair with rfl|rfl
      · exact False.elim (outside hv)
      · exact False.elim (outside (fun i hi => neg_eq_zero.mp (hv i hi)))
  · exact fun h => Or.inl h

#print axioms Mirror.copy_second
#print axioms attach_extends
end E949.External

