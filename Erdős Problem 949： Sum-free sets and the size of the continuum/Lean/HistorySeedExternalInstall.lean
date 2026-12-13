import HistoryRootHit
import HistoryLemmaThree

namespace E949.External
open E949.Restriction E949.Restriction.Padding E949.Ranked E949.History
open scoped Classical
noncomputable section
variable {ι α : Type} [LinearOrder α] [OrderBot α] {P Q : Piece ι}
    {K : Data ι α} {f : ↥P.coords → ↥Q.coords}
    {send : (↥P.coords → ℚ) → (↥Q.coords → ℚ)}

def install (B : Piece ι) (S : Set (↥B.coords → ℚ)) : Piece ι :=
  ⟨B.coords,B.finite,{v | Supported B.coords v ∧ pull Subtype.val v ∈ S}⟩

omit [LinearOrder α] [OrderBot α] in
theorem frame_install (K : Data ι α) (B : Piece ι) (S : Set (↥B.coords → ℚ)) :
    frame K (install B S) = replaceSpectrum (frame K B) S := by
  have eq : pull (Subtype.val : ↥B.coords → ι) '' (install B S).spectrum = S := by
    ext w
    constructor
    · rintro ⟨v,⟨_,hv⟩,rfl⟩
      exact hv
    · intro hw
      let v : ι → ℚ := fun i => if h : i ∈ B.coords then w ⟨i,h⟩ else 0
      have eq' : pull (Subtype.val : ↥B.coords → ι) v = w := by
        funext i
        exact dite_eq_left i.property
      exact ⟨v,⟨fun _ h => dite_eq_right h,by rwa [eq']⟩,eq'⟩
  exact congrArg (replaceSpectrum (frame K B)) eq

theorem install_valid {B : Piece ι} {S : Set (↥B.coords → ℚ)}
    (syn : HasSyntax (replaceSpectrum (frame K B) S))
    (cond : Condition Move Good (full (replaceSpectrum (frame K B) S))) :
    Valid K (install B S) := by
  refine ⟨fun _ h => h.1,?_⟩
  rw [frame_install]
  exact ⟨syn,cond⟩

theorem install_extends {B : Piece ι} {S : Set (↥B.coords → ℚ)}
    (p : Carried P.coords P.spectrum) (sub : P.coords ⊆ B.coords)
    (e : ∀ u, pad P B u ∈ S ↔ u ∈ (frame K P).spectrum) :
    Extends (install B S) P := by
  refine ⟨sub,?_⟩
  intro v hv
  have vb : Supported B.coords v := fun i n => hv i (fun h => n (sub h))
  change (Supported B.coords v ∧ pull (Subtype.val : ↥B.coords → ι) v ∈ S) ↔ v ∈ P.spectrum
  rw [and_iff_right vb,← pad_supported sub v hv,e,restrict_injective p hv K]

theorem Mirror.right_spectrum (m : Mirror K P Q f send) {B : Piece ι} {S : Set (↥B.coords → ℚ)}
    (e : ∀ u, (pad Q B ∘ send) u ∈ S ↔ u ∈ (frame K P).spectrum) :
    ∀ u, pad Q B u ∈ S ↔ u ∈ (frame K Q).spectrum := by
  intro u
  have restore : send (pull f u) = u :=
    m.ext.labels.restore (fun i h => False.elim (h (m.onto i)))
  have spec : (frame K Q).spectrum = send '' (frame K P).spectrum := m.ext.spec
  rw [spec]
  have localEq := e (pull f u)
  rw [Function.comp_apply,restore] at localEq
  rw [localEq]
  constructor
  · exact fun h => ⟨_,h,restore⟩
  · rintro ⟨x,hx,rfl⟩
    have same : pull f (send x) = x := m.ext.labels.injective restore
    rwa [same]

theorem Mirror.install_hit (m : Mirror K P Q f send)
    (p : Valid K P) (q : Valid K Q)
    {x y : ι → ℚ} (hx : Supported P.coords x) (hy : Supported Q.coords y)
    (correspond : send (pull Subtype.val x) = pull Subtype.val y)
    (S : Set (↥(combine P Q).coords → ℚ))
    (cond : Condition Move Good (full (replaceSpectrum (frame K (combine P Q)) S)))
    (syn : HasSyntax (frame K P) → HasSyntax (replaceSpectrum (frame K (combine P Q)) S))
    (hit : pad P (combine P Q) (pull Subtype.val x) +
      (pad Q (combine P Q) ∘ send) (pull Subtype.val x) ∈ S)
    (ls : ∀ u, pad P (combine P Q) u ∈ S ↔ u ∈ (frame K P).spectrum)
    (rs : ∀ u, (pad Q (combine P Q) ∘ send) u ∈ S ↔ u ∈ (frame K P).spectrum) :
    ∃ T, Valid K T ∧ Extends T P ∧ Extends T Q ∧ x+y ∈ T.spectrum := by
  have subL : P.coords ⊆ (combine P Q).coords := Set.subset_union_left
  have subR : Q.coords ⊆ (combine P Q).coords := Set.subset_union_right
  refine ⟨install (combine P Q) S,install_valid (syn p.2.1) cond,
    install_extends p.1 subL ls,install_extends q.1 subR (m.right_spectrum rs),?_,?_⟩
  · intro i n
    rw [Pi.add_apply,hx i (fun h => n (subL h)),hy i (fun h => n (subR h)),zero_add]
  · rw [Function.comp_apply,correspond,pad_supported subL x hx,pad_supported subR y hy] at hit
    exact hit

#print axioms Mirror.install_hit
end
end E949.External
