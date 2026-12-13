import Mathlib
open MeasureTheory MeasureTheory.Measure Set
namespace SymHolder
variable {K T : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [CompactSpace K] [T2Space K]
  [AddCommGroup T] [TopologicalSpace T] [T2Space T]

private theorem compact_graph (μ : Measure K) [IsProbabilityMeasure μ]
    {A : Set K} {φ : K → ℝ} (hf : Measurable φ) (ha : MeasurableSet A) (hp : μ A ≠ 0) :
    ∃ B : Set K, IsCompact B ∧ B ⊆ A ∧ μ B ≠ 0 ∧ ContinuousOn φ B := by
  let F : K → K × ℝ := fun x => (x,φ x)
  let G : Set (K × ℝ) := {p | p.1 ∈ A ∧ φ p.1 = p.2}
  have mf : Measurable F := measurable_id.prodMk hf
  have mg : MeasurableSet G :=
    (ha.preimage measurable_fst).inter (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)
  obtain ⟨C,sub,cc,lt⟩ := mg.exists_isCompact_diff_lt (μ := μ.map F) (measure_ne_top _ _) hp
  let B := Prod.fst '' C
  have bc : IsCompact B := cc.image continuous_fst
  have cb : B ⊆ A := by rintro _ ⟨p,h,rfl⟩; exact (sub h).1
  refine ⟨B,bc,cb,?_,?_⟩
  · rw [Measure.map_apply mf (mg.diff cc.isClosed.measurableSet)] at lt
    intro zero
    apply lt.not_ge
    have eq := measure_diff_add_inter (μ := μ) A bc.isClosed.measurableSet
    rw [inter_eq_right.mpr cb,zero,add_zero] at eq
    rw [← eq]
    apply measure_mono
    exact fun x hx => ⟨⟨hx.1,rfl⟩,fun bad => hx.2 ⟨F x,bad,rfl⟩⟩
  · apply continuousOn_iff_isClosed.mpr
    intro D hd
    refine ⟨_,((cc.inter_right (hd.preimage continuous_snd)).image continuous_fst).isClosed,?_⟩
    ext x
    constructor
    · rintro ⟨hx,⟨p,hp,rfl⟩⟩
      exact ⟨⟨p,⟨hp,show p.2 ∈ D by rw [← (sub hp).2]; exact hx⟩,rfl⟩,p,hp,rfl⟩
    · rintro ⟨⟨p,⟨hp,hd⟩,rfl⟩,hb⟩
      exact ⟨show φ p.1 ∈ D by rw [(sub hp).2]; exact hd,hb⟩
theorem descend (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : K →+ T) (hc : Continuous π)
    (ν : Measure π.ker) [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]
    {S A : Set K} {φ : K → ℝ} (hs : MeasurableSet S) (hf : Measurable φ)
    (ha : MeasurableSet A) (sub : A ⊆ S) (hp : μ A ≠ 0)
    (plate : ∀ x ∈ A, 0.98 ≤ ν.real {h : π.ker | x + (h:K) ∈ S ∧ φ (x + (h:K)) = φ x}) :
    ∃ B : Set K, ∃ b : π.range → ℝ, IsCompact B ∧ B ⊆ A ∧ μ B ≠ 0 ∧
      ContinuousOn b (π.rangeRestrict '' B) ∧ (∀ x ∈ B, b (π.rangeRestrict x) = φ x) ∧
      ∀ x, π.rangeRestrict x ∈ π.rangeRestrict '' B →
        0.98 ≤ ν.real {h : π.ker | x + (h:K) ∈ S ∧ φ (x + (h:K)) = b (π.rangeRestrict x)} := by
  classical
  let R (x : K) (v : ℝ) := {h : π.ker | x + (h:K) ∈ S ∧ φ (x + (h:K)) = v}
  have transfer (x y : K) (hy : y ∈ A) (e : π.rangeRestrict y = π.rangeRestrict x) :
      0.98 ≤ ν.real (R x (φ y)) := by
    let t : π.ker := ⟨x-y,AddMonoidHom.mem_ker.mpr (by
      rw [map_sub,sub_eq_zero]; exact congrArg Subtype.val e.symm)⟩
    have eq : R x (φ y) = (fun z => t+z) ⁻¹' R y (φ y) := by
      ext h
      have d : y + ((t+h:π.ker):K) = x + (h:K) := by
        change y + (x-y+(h:K)) = _
        abel
      simp only [R,mem_preimage,mem_setOf_eq,d]
    rw [eq,Measure.real,measure_preimage_add]
    exact plate y hy
  have unique (x y : K) (hx : x ∈ A) (hy : y ∈ A)
      (e : π.rangeRestrict y = π.rangeRestrict x) : φ y = φ x := by
    by_contra ne
    have dis : Disjoint (R x (φ y)) (R x (φ x)) :=
      Set.disjoint_left.mpr fun _ h k => ne (h.2.symm.trans k.2)
    have m : Measurable (fun h : π.ker => x + (h:K)) := by fun_prop
    have ms : MeasurableSet (R x (φ x)) :=
      (hs.preimage m).inter (measurableSet_eq_fun (hf.comp m) measurable_const)
    have le := measureReal_mono (μ := ν) (subset_univ (R x (φ y) ∪ R x (φ x)))
    rw [measureReal_union dis ms,show ν.real univ = 1 by simp [Measure.real]] at le
    linarith [transfer x y hy e,transfer x x hx rfl]
  obtain ⟨B,cb,ba,pb,fc⟩ := compact_graph μ hf ha hp
  let b (q : π.range) := if h : q ∈ π.rangeRestrict '' B then φ (Classical.choose h) else 0
  have lift (x : K) (hx : x ∈ B) : b (π.rangeRestrict x) = φ x := by
    have h := mem_image_of_mem π.rangeRestrict hx
    unfold b
    rw [dif_pos h]
    exact unique x _ (ba hx) (ba (Classical.choose_spec h).1) (Classical.choose_spec h).2
  refine ⟨B,b,cb,ba,pb,?_,lift,?_⟩
  · apply continuousOn_iff_isClosed.mpr
    intro D hd
    obtain ⟨U,hu,eq⟩ := continuousOn_iff_isClosed.mp fc D hd
    have cp : Continuous π.rangeRestrict := hc.subtype_mk _
    refine ⟨_,((cb.inter_right hu).image cp).isClosed,?_⟩
    ext q
    constructor
    · rintro ⟨h,⟨x,hx,rfl⟩⟩
      rw [mem_preimage,lift x hx] at h
      have he : x ∈ U ∩ B := eq ▸ (show x ∈ φ ⁻¹' D ∩ B from ⟨h,hx⟩)
      exact ⟨⟨x,⟨hx,he.1⟩,rfl⟩,x,hx,rfl⟩
    · rintro ⟨⟨x,⟨hx,h⟩,rfl⟩,hb⟩
      have he : x ∈ φ ⁻¹' D ∩ B := by rw [eq]; exact ⟨h,hx⟩
      exact ⟨show b (π.rangeRestrict x) ∈ D by rw [lift x hx]; exact he.1,hb⟩
  · rintro x ⟨y,hy,e⟩
    rw [← e,lift y hy]
    exact transfer x y (ba hy) e

#print axioms descend
end SymHolder
