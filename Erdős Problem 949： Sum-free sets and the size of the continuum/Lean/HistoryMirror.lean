import HistoryExternal

namespace E949.External
open E949.Restriction E949.Restriction.Padding E949.History
open scoped Classical

variable {ι α : Type} [LinearOrder α] [OrderBot α] {P Q : Piece ι}
    {K : Data ι α} {f : ↥P.coords → ↥Q.coords}
    {send : (↥P.coords → ℚ) → (↥Q.coords → ℚ)}

structure Mirror (K : Data ι α) (P Q : Piece ι) (f : ↥P.coords → ↥Q.coords)
    (send : (↥P.coords → ℚ) → (↥Q.coords → ℚ)) : Prop where
  ext : Extension (full (frame K P)) (full (frame K Q)) f send
  fixed : ∀ i : ↥P.coords, i.val ∈ Q.coords → (f i).val = i.val

theorem Mirror.onto (m : Mirror K P Q f send) : Function.Surjective f := by
  intro j
  have h : j ∈ (full (frame K Q)).live := Set.mem_univ j
  rw [m.ext.range_eq] at h
  exact h

theorem Mirror.back (m : Mirror K P Q f send) (i) (h : (f i).val ∈ P.coords) :
    (f i).val = i.val := by
  let k : ↥P.coords := ⟨(f i).val,h⟩
  have eq : f k = f i := Subtype.ext (m.fixed k (f i).property)
  exact congrArg Subtype.val (m.ext.injective eq)

theorem Mirror.common (m : Mirror K P Q f send) (v : ι → ℚ)
    (a : Supported P.coords v) (b : Supported Q.coords v) :
    send (pull Subtype.val v) = pull Subtype.val v := by
  funext j
  obtain ⟨i,rfl⟩ := m.onto j
  refine (m.ext.labels.1 (pull (Subtype.val : ↥P.coords → ι) v) i).trans ?_
  change v i.val = v (f i).val
  by_cases hi : i.val ∈ Q.coords
  · rw [m.fixed i hi]
  · have outside : (f i).val ∉ P.coords := by
      intro h
      exact hi ((m.back i h) ▸ (f i).property)
    exact (b _ hi).trans (a _ outside).symm

theorem Mirror.agree (m : Mirror K P Q f send)
    (p : Carried P.coords P.spectrum) (q : Carried Q.coords Q.spectrum)
    (v : ι → ℚ) (a : Supported P.coords v) (b : Supported Q.coords v) :
    v ∈ P.spectrum ↔ v ∈ Q.spectrum := by
  rw [← restrict_injective p a K,← restrict_injective q b K]
  have spec : (frame K Q).spectrum = send '' (frame K P).spectrum := m.ext.spec
  rw [spec,← m.common v a b]
  constructor
  · exact fun h => ⟨_,h,rfl⟩
  · rintro ⟨x,hx,e⟩
    exact (m.ext.labels.injective e) ▸ hx

theorem Mirror.strengthens (m : Mirror K P Q f send)
    (p : Carried P.coords P.spectrum) (q : Carried Q.coords Q.spectrum) :
    Extends (combine P Q) P ∧ Extends (combine P Q) Q := by
  constructor
  · refine ⟨Set.subset_union_left,?_⟩
    intro v hv
    constructor
    · rintro (h|h)
      · exact h
      · exact (m.agree p q v hv (q v h)).mpr h
    · exact fun h => Or.inl h
  · refine ⟨Set.subset_union_right,?_⟩
    intro v hv
    constructor
    · rintro (h|h)
      · exact (m.agree p q v (p v h) hv).mp h
      · exact h
    · exact fun h => Or.inr h

def Clear (K : Data ι α) (P Q : Piece ι) : Prop :=
  ∀ i ∈ P.coords ∩ Q.coords, ∀ j ∈ P.coords ∩ Q.coords, i ≠ j →
    ∀ k ∈ P.coords ∪ Q.coords, k ∈ K.closure i j → k ∈ P.coords ∩ Q.coords

def High (K : Data ι α) (P Q : Piece ι) : Prop :=
  ∀ i ∈ P.coords \ Q.coords, ∀ j ∈ Q.coords \ P.coords,
    ∀ k ∈ P.coords ∩ Q.coords, K.ht k ≤ K.pair i j

def inL (P Q : Piece ι) : ↥P.coords → ↥(combine P Q).coords :=
  inc (P := P) (Q := combine P Q) Set.subset_union_left

def inR (P Q : Piece ι) : ↥Q.coords → ↥(combine P Q).coords :=
  inc (P := Q) (Q := combine P Q) Set.subset_union_right

theorem Mirror.copy (m : Mirror K P Q f send) (clear : Clear K P Q) (high : High K P Q) :
    CopyTable Set.univ (inL P Q) (inR P Q ∘ f) (frame K (combine P Q)).ht
      (frame K (combine P Q)).pair (frame K (combine P Q)).closure False ⊥ := by
  have shared : ∀ i ∈ root Set.univ (inL P Q) (inR P Q ∘ f),
      i.val ∈ P.coords ∩ Q.coords := by
    intro i hi
    have eq : i.val = (f i).val := congrArg (Subtype.val : ↥(combine P Q).coords → ι) hi.2
    exact ⟨i.property,eq.symm ▸ (f i).property⟩
  have privateL : ∀ i ∈ petal Set.univ (inL P Q) (inR P Q ∘ f),
      i.val ∈ P.coords \ Q.coords := by
    intro i hi
    exact ⟨i.property, fun h => hi.2 (Subtype.ext (m.fixed i h).symm)⟩
  have privateR : ∀ i ∈ petal Set.univ (inL P Q) (inR P Q ∘ f),
      (f i).val ∈ Q.coords \ P.coords := by
    intro i hi
    exact ⟨(f i).property, fun h => hi.2 (Subtype.ext (m.back i h).symm)⟩
  constructor
  · intro i _ j _ eq
    exact Subtype.ext (congrArg (Subtype.val : ↥(combine P Q).coords → ι) eq)
  · intro i _ j _ eq
    exact m.ext.injective (Subtype.ext (congrArg (Subtype.val : ↥(combine P Q).coords → ι) eq))
  · intro i _ j _ eq
    have same : i.val = (f j).val := congrArg (Subtype.val : ↥(combine P Q).coords → ι) eq
    exact Subtype.ext (same.trans (m.back j (same ▸ i.property)))
  · intro i hi j hj ne k hk
    have closed := clear _ (shared i hi) _ (shared j hj) (fun eq => ne (Subtype.ext eq))
    exact ⟨fun h => (privateL k hk).2 (closed k.val (Or.inl k.property) h).2,
      fun h => (privateR k hk).2 (closed (f k).val (Or.inr (f k).property) h).1⟩
  · intro i hi j hj k hk rootCase
    have eq := rootCase.resolve_left id
    have bound := high _ (privateL i hi) _ (privateR j hj) _ (shared k ⟨hk,eq⟩)
    exact ⟨bound,by rw [← eq]; exact bound⟩
  · exact False.elim
  · exact False.elim

#print axioms Mirror.strengthens
#print axioms Mirror.copy
end E949.External


