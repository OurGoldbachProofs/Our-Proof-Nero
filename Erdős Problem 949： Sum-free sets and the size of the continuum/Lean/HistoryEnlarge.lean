import HistoryExternal
import HistoryFresh

namespace E949.External
open E949.Restriction E949.Restriction.Padding E949.History
open scoped Classical

variable {ι α : Type} [LinearOrder α] [OrderBot α] {P Q T : Piece ι}
    {K : Data ι α}

theorem Extends.refl (P : Piece ι) : Extends P P :=
  ⟨Set.Subset.rfl,fun _ _ => Iff.rfl⟩

theorem Extends.trans (a : Extends T Q) (b : Extends Q P) : Extends T P := by
  refine ⟨b.1.trans a.1,?_⟩
  intro v hv
  exact (a.2 v (fun i hi => hv i (fun h => hi (b.1 h)))).trans (b.2 v hv)

theorem Extends.antisymm (p : Valid K P) (q : Valid K Q)
    (a : Extends P Q) (b : Extends Q P) : P = Q := by
  have eq := Set.Subset.antisymm a.1 b.1
  have spectra : P.spectrum = Q.spectrum := by
    ext v
    exact ⟨fun hv => (b.2 v (p.1 v hv)).mpr hv,fun hv => (a.2 v (q.1 v hv)).mpr hv⟩
  cases P
  cases Q
  simp only at eq spectra
  cases eq
  cases spectra
  rfl

theorem Valid.enlarge (p : Valid K P) (sub : P.coords ⊆ Q.coords)
    (spec : Q.spectrum = P.spectrum) : Valid K Q ∧ Extends Q P := by
  have eq : (frame K Q).spectrum = pad P Q '' (frame K P).spectrum := by
    rw [pad_image K sub p.1]
    change pull (Subtype.val : ↥Q.coords → ι) '' Q.spectrum = _
    rw [spec]
  let Y : State α := ⟨frame K Q, inc sub '' Set.univ⟩
  have ex : Extension (full (frame K P)) Y (inc sub) (pad P Q) :=
    ⟨rfl,inc_inj sub,labels sub,inc_branch K sub,rfl,eq⟩
  refine ⟨⟨?_,?_,add_fresh_coordinates ex p.2.2⟩,sub,?_⟩
  · rw [spec]
    exact fun v hv i hi => p.1 v hv i (fun h => hi (sub h))
  · letI : Fintype (frame K Q).coord := Q.finite.fintype
    let b := (Fintype.equivFin (frame K Q).coord).symm
    refine ⟨_,b,?_⟩
    rw [eq]
    exact p.2.1.linear_image (Y := frame K Q) (labels sub).linear b
  · intro v _
    rw [spec]

theorem Valid.add_coords (p : Valid K P) {A : Set ι} (fin : A.Finite) :
    ∃ Q, Valid K Q ∧ Extends Q P ∧ Q.coords = P.coords ∪ A ∧ Q.spectrum = P.spectrum := by
  let Q : Piece ι := ⟨P.coords ∪ A,P.finite.union fin,P.spectrum⟩
  have both := p.enlarge (Q := Q) Set.subset_union_left rfl
  exact ⟨Q,both.1,both.2,rfl,rfl⟩

#print axioms Valid.add_coords
#print axioms Extends.antisymm
end E949.External

