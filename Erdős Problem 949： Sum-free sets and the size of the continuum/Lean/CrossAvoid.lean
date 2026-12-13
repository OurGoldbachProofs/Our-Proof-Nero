import InitialDefs
import HistoryGroup
import HistoryBranches
import HullFinite

namespace E949.External
open E949.Restriction E949.Restriction.Padding E949.History E949.Ranked
open scoped Classical

private theorem project_offset {ι ν : Type} {l r : ι → ν}
    {right : (ι → ℚ) → (ν → ℚ)} {p : ι → ℚ} {S : Set (ι → ℚ)}
    (D : Twin l r) (hr : Relabels r right) {w}
    (hw : w ∈ offsets D.side (right '' S) (right p)) : p + pull l w ∈ S := by
  have same : pull l w = pull r w := by
    funext i
    by_cases h : l i = r i
    · exact congrArg w h
    have hl' : D.side (l i) ≠ none := by
      intro e
      have eq := D.onR (l i) (Or.inl e)
      rw [D.left] at eq
      exact h eq.symm
    have hr' : D.side (r i) ≠ none := by
      intro e
      have eq := D.onL (r i) (Or.inl e)
      rw [D.right] at eq
      exact h eq
    exact (hw.1 _ hl').trans (hw.1 _ hr').symm
  obtain ⟨z,hz,e⟩ := hw.2
  rw [same,← hr.retract p]
  change pull r (right p + w) ∈ S
  rwa [← e,hr.retract]

variable {ι α : Type} [LinearOrder α] [OrderBot α] {P Q : Piece ι}
    {K : Data ι α} {f : ↥P.coords → ↥Q.coords}
    {send : (↥P.coords → ℚ) → (↥Q.coords → ℚ)}
    {x : ι → ℚ} {J : Set ι} {R : Finset ι}

theorem Mirror.avoid (m : Mirror K P Q f send) (p : Valid K P)
    (D : Twin (inL P Q) (inR P Q ∘ f))
    (hx : Supported P.coords x) (neg : x ∉ P.spectrum) (dbl : x+x ∉ P.spectrum)
    {j : ↥P.coords} (priv : j.val ∉ J) (mark : x j.val ≠ 0)
    (high : rank K.ht K.pair R < K.ht j.val)
    (root : ∀ i ∈ P.coords ∩ Q.coords, i ∈ R) (no : ¬ RootDanger K P x J R) :
    let left := pad P (combine P Q)
    let right := pad Q (combine P Q) ∘ send
    let p0 := pull (Subtype.val : ↥P.coords → ι) x
    let C := dyHull (insert (left p0) (offsets D.side (right '' (frame K P).spectrum) (right p0)))
    ∀ u ∈ C, ∀ v ∈ C, u-v ∉ left '' (frame K P).spectrum := by
  intro left right p0 C u hu v hv h
  have hl : Relabels (inL P Q) left :=
    labels (P := P) (Q := combine P Q) Set.subset_union_left
  have hr : Relabels (inR P Q ∘ f) right :=
    m.ext.labels.compose (labels (P := Q) (Q := combine P Q) Set.subset_union_right)
  have hd : pull (inL P Q) u - pull (inL P Q) v ∈ (frame K P).spectrum := by
    obtain ⟨t,ht,he⟩ := h
    change pull (inL P Q) (u-v) ∈ (frame K P).spectrum
    rwa [← he,hl.retract]
  have ne : u ≠ v := by
    intro eq
    rw [eq,sub_self] at hd
    exact p.2.2.initial.2.1 0 hd 0 hd (by rwa [zero_add])
  obtain ⟨U,sub,fin,inh,hu',hv'⟩ := dyHull_finite hu hv ne
  let V := pull (inL P Q) '' U
  have support : ∀ t ∈ V, ∀ i : ↥P.coords, t i ≠ 0 → i.val ∈ R := by
    rintro _ ⟨w,hw,rfl⟩ i hi
    have e : D.side (inL P Q i) = none := by
      by_contra he
      exact hi ((sub hw).1 _ he)
    have he := D.onR (inL P Q i) (Or.inl e)
    rw [D.left] at he
    have eq : (f i).val = i.val := congrArg (Subtype.val : ↥(combine P Q).coords → ι) he
    exact root i.val ⟨i.property,eq ▸ (f i).property⟩
  let : Fintype (frame K P).coord := P.finite.fintype
  have inc : (active V).image (Subtype.val : ↥P.coords → ι) ⊆ R := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨w,hw,hn⟩ := mem_active.mp ha
    exact support w hw a hn
  have low := lt_of_le_of_lt ((rank_subtype K P (active V)).symm.le.trans
    (global_rank_mono K inc)) high
  have hxx : Supported P.coords (x+x) := by
    intro i hi
    rw [Pi.add_apply,hx i hi,zero_add]
  obtain ⟨a,ha⟩ := dyHull_mix.mp hu'
  obtain ⟨b,hb⟩ := dyHull_mix.mp hv'
  have ma := pull_mix (inL P Q) ha
  have mb := pull_mix (inL P Q) hb
  rw [hl.retract] at ma mb
  refine no ⟨j,V,priv,⟨mark,low,inh.image _,fin.image _,?_,
    fun e => neg ((restrict_injective p.1 hx K).mp e),
    fun e => dbl ((restrict_injective p.1 hxx K).mp e),
    ⟨_,_,a,b,ma,mb,hd⟩⟩,support⟩
  rintro _ ⟨w,hw,rfl⟩
  exact project_offset D hr (sub hw)

#print axioms Mirror.avoid
end E949.External
