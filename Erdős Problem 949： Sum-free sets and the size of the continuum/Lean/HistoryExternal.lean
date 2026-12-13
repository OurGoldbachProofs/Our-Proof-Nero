import HistoryThin
import HistorySyntaxMove
import HistoryFull

namespace E949.External
open E949.Restriction E949.Restriction.Padding E949.Ranked E949.History
open scoped Classical
noncomputable section

structure Data (ι α : Type) where
  ht : ι → α
  pair : ι → ι → α
  closure : ι → ι → Set ι

structure Piece (ι : Type) where
  coords : Set ι
  finite : coords.Finite
  spectrum : Set (ι → ℚ)

variable {ι α : Type} [LinearOrder α] [OrderBot α] {P Q : Piece ι}

abbrev frame (K : Data ι α) (P : Piece ι) : Frame α where
  coord := ↥P.coords
  finite := P.finite.fintype
  ht i := K.ht i.val
  pair i j := K.pair i.val j.val
  closure i j := Subtype.val ⁻¹' K.closure i.val j.val
  spectrum := pull (Subtype.val : ↥P.coords → ι) '' P.spectrum

def Valid (K : Data ι α) (P : Piece ι) : Prop :=
  Carried P.coords P.spectrum ∧ HasSyntax (frame K P) ∧ Condition Move Good (full (frame K P))

def Extends (Q P : Piece ι) : Prop :=
  P.coords ⊆ Q.coords ∧ ∀ v, Supported P.coords v → (v ∈ Q.spectrum ↔ v ∈ P.spectrum)

def Compatible (K : Data ι α) (P Q : Piece ι) : Prop :=
  ∃ T, Valid K T ∧ Extends T P ∧ Extends T Q

def combine (P Q : Piece ι) : Piece ι :=
  ⟨P.coords ∪ Q.coords, P.finite.union Q.finite, P.spectrum ∪ Q.spectrum⟩

theorem carried_combine (p : Carried P.coords P.spectrum) (q : Carried Q.coords Q.spectrum) :
    Carried (combine P Q).coords (combine P Q).spectrum := by
  rintro v (hv | hv) i hi
  · exact p v hv i (fun h => hi (Or.inl h))
  · exact q v hv i (fun h => hi (Or.inr h))

def inc (sub : P.coords ⊆ Q.coords) : ↥P.coords → ↥Q.coords := fun i => ⟨i.val,sub i.property⟩

def pad (P Q : Piece ι) (x : ↥P.coords → ℚ) (i : ↥Q.coords) : ℚ :=
  if h : i.val ∈ P.coords then x ⟨i.val,h⟩ else 0

theorem inc_inj (sub : P.coords ⊆ Q.coords) : Function.Injective (inc sub) :=
  fun _ _ e => Subtype.ext (congrArg (Subtype.val : ↥Q.coords → ι) e)

theorem labels (sub : P.coords ⊆ Q.coords) : Relabels (inc sub) (pad P Q) := by
  constructor
  · intro x i
    exact dite_eq_left i.property
  · intro x i hi
    apply dite_eq_right
    intro h
    exact hi ⟨⟨i.val,h⟩,Subtype.ext rfl⟩

theorem pad_pull (sub : P.coords ⊆ Q.coords) (c : Carried P.coords P.spectrum)
    (v : ι → ℚ) (hv : v ∈ P.spectrum) :
    pad P Q (pull Subtype.val v) = pull Subtype.val v := by
  funext i
  unfold pad
  split
  · rfl
  · rename_i outside
    exact (c v hv i.val outside).symm

theorem pad_image (K : Data ι α) (sub : P.coords ⊆ Q.coords)
    (c : Carried P.coords P.spectrum) :
    pad P Q '' (frame K P).spectrum = pull (Subtype.val : ↥Q.coords → ι) '' P.spectrum := by
  ext z
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,(pad_pull sub c v hv).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,pad_pull sub c v hv⟩

theorem inc_rank (K : Data ι α) (sub : P.coords ⊆ Q.coords)
    (D : Finset (frame K P).coord) :
    rank (frame K Q).ht (frame K Q).pair (@Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) (inc sub) D) =
      rank (frame K P).ht (frame K P).pair D := by
  unfold rank
  simp only [Finset.sup_image,Function.comp_def,(inc_inj sub).eq_iff]
  <;> rfl

theorem inc_branch (K : Data ι α) (sub : P.coords ⊆ Q.coords) :
    Branch (frame K P) (frame K Q) Set.univ (inc sub) where
  order _ _ _ _ := Iff.rfl
  comparison i _ D _ := Iff.of_eq (congrArg (fun z => z < (frame K P).ht i) (inc_rank K sub D).symm)
  closure _ _ _ _ _ _ _ := Iff.rfl

theorem restrict_injective (h : Carried P.coords P.spectrum)
    {v : ι → ℚ} (hs : Supported P.coords v) (K : Data ι α) :
    pull (Subtype.val : ↥P.coords → ι) v ∈ (frame K P).spectrum ↔ v ∈ P.spectrum := by
  constructor
  · rintro ⟨w,hw,eq⟩
    have same : w = v := by
      funext i
      by_cases hi : i ∈ P.coords
      · exact congrFun eq (⟨i,hi⟩ : ↥P.coords)
      · exact (h w hw i hi).trans (hs i hi).symm
    exact same ▸ hw
  · exact fun hv => ⟨v,hv,rfl⟩

#print axioms inc_branch
#print axioms restrict_injective
end
end E949.External



