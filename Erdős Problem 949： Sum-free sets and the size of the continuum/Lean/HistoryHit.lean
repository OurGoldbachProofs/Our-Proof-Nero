import HistorySecond

namespace E949.External
open E949.Restriction E949.Restriction.Padding E949.History E949.Ranked
open scoped Classical

variable {ι α : Type} [LinearOrder α] [OrderBot α] {P Q : Piece ι}
    {K : Data ι α} {f : ↥P.coords → ↥Q.coords}
    {send : (↥P.coords → ℚ) → (↥Q.coords → ℚ)}
    {x y : ι → ℚ} {j : ↥P.coords} {U : Set (↥P.coords → ℚ)}

theorem Mirror.second_move (m : Mirror K P Q f send)
    (p : Carried P.coords P.spectrum) (q : Carried Q.coords Q.spectrum)
    (clear : Clear K P Q) (tall : Tall K P Q)
    (same : ∀ i : ↥P.coords, K.ht i.val = K.ht (f i).val)
    (hx : Supported P.coords x) (hy : Supported Q.coords y)
    (correspond : send (pull Subtype.val x) = pull Subtype.val y)
    (priv : j.val ∉ Q.coords)
    (danger : Danger (frame K P) (pull Subtype.val x) j U)
    (low : ∀ i : ↥P.coords, i.val ∉ Q.coords → Below (frame K P) U i) :
    Move (full (frame K P)) (full (frame K (attachPair (combine P Q) (x+y)))) := by
  have subL : P.coords ⊆ (combine P Q).coords := Set.subset_union_left
  have subR : Q.coords ⊆ (combine P Q).coords := Set.subset_union_right
  let Z := attachPair (combine P Q) (x+y)
  have bl : Branch (frame K P) (frame K Z) Set.univ (inL P Q) := by
    have b := inc_branch K subL
    exact ⟨b.order,b.comparison,b.closure⟩
  have br : Branch (frame K Q) (frame K Z) Set.univ (inR P Q) := by
    have b := inc_branch K subR
    exact ⟨b.order,b.comparison,b.closure⟩
  refine ⟨inL P Q,inR P Q ∘ f,pad P (combine P Q),pad Q (combine P Q) ∘ send,
    labels subL,m.ext.labels.compose (labels subR),bl,
    m.ext.branch.compose br m.ext.injective (fun _ _ => Set.mem_univ _),
    ?_,Or.inr ⟨pull Subtype.val x,j,U,danger,⟨Set.mem_univ _,?_⟩,
      m.copy_second clear tall same low,?_⟩⟩
  · ext z
    constructor
    · intro _
      rcases (show z.val ∈ P.coords ∪ Q.coords from z.property) with hz|hz
      · exact Or.inl ⟨⟨z.val,hz⟩,Set.mem_univ _,Subtype.ext rfl⟩
      · obtain ⟨i,hi⟩ := m.onto (⟨z.val,hz⟩ : ↥Q.coords)
        exact Or.inr ⟨i,Set.mem_univ _,congrArg (inR P Q) hi⟩
    · exact fun _ => Set.mem_univ _
  · intro shared
    have eq : j.val = (f j).val := congrArg (Subtype.val : ↥(combine P Q).coords → ι) shared
    exact priv (eq.symm ▸ (f j).property)
  · have right : pad Q (combine P Q) '' (frame K Q).spectrum =
        (pad Q (combine P Q) ∘ send) '' (frame K P).spectrum := by
      have h : (frame K Q).spectrum = send '' (frame K P).spectrum := m.ext.spec
      rw [h,Set.image_image]
      <;> rfl
    change pull (Subtype.val : ↥(combine P Q).coords → ι) ''
      ((P.spectrum ∪ Q.spectrum) ∪ {x+y,-(x+y)}) =
      (pad P (combine P Q) '' (frame K P).spectrum ∪
       (pad Q (combine P Q) ∘ send) '' (frame K P).spectrum) ∪
       {pad P (combine P Q) (pull Subtype.val x) +
         pad Q (combine P Q) (send (pull Subtype.val x)),
        -(pad P (combine P Q) (pull Subtype.val x) +
         pad Q (combine P Q) (send (pull Subtype.val x)))}
    rw [← right,pad_image K subL p,pad_image K subR q,correspond,
      pad_supported subL x hx,pad_supported subR y hy,
      Set.image_union,Set.image_union,Set.image_insert_eq,Set.image_singleton]
    <;> rfl

theorem Mirror.hit (m : Mirror K P Q f send)
    (p : Valid K P) (q : Valid K Q)
    (clear : Clear K P Q) (tall : Tall K P Q)
    (same : ∀ i : ↥P.coords, K.ht i.val = K.ht (f i).val)
    (hx : Supported P.coords x) (hy : Supported Q.coords y)
    (correspond : send (pull Subtype.val x) = pull Subtype.val y)
    (priv : j.val ∉ Q.coords)
    (danger : Danger (frame K P) (pull Subtype.val x) j U)
    (low : ∀ i : ↥P.coords, i.val ∉ Q.coords → Below (frame K P) U i) :
    ∃ T, Valid K T ∧ Extends T P ∧ Extends T Q ∧ x+y ∈ T.spectrum := by
  have move := m.second_move p.1 q.1 clear tall same hx hy correspond priv danger low
  have carried : Supported (combine P Q).coords (x+y) := by
    intro i hi
    rw [Pi.add_apply,hx i (fun h => hi (Or.inl h)),hy i (fun h => hi (Or.inr h)),zero_add]
  have extra := carry_pair (carried_combine p.1 q.1) carried
  have left : ¬ Supported P.coords (x+y) := by
    intro h
    have outside : (f j).val ∉ P.coords := fun mem => priv ((m.back j mem) ▸ (f j).property)
    have vanish := h _ outside
    rw [Pi.add_apply,hx _ outside,zero_add] at vanish
    have eq := m.ext.labels.1 (pull (Subtype.val : ↥P.coords → ι) x) j
    have val : y (f j).val = x j.val :=
      (congrFun correspond (f j)).symm.trans eq
    exact danger.1 (val.symm.trans vanish)
  have right : ¬ Supported Q.coords (x+y) := by
    intro h
    have vanish := h _ priv
    rw [Pi.add_apply,hy _ priv,add_zero] at vanish
    exact danger.1 vanish
  obtain ⟨sp,sq⟩ := m.strengthens p.1 q.1
  exact ⟨attachPair (combine P Q) (x+y),⟨extra,move_syntax p.2.1 move,p.2.2.next move⟩,
    attach_extends sp left, attach_extends sq right, Or.inr (Or.inl rfl)⟩

#print axioms Mirror.hit
end E949.External
