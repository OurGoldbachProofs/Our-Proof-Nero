import Q484.Geometry.AbelianTopology
import Q484.Local.ClosedGroupDimension

namespace Q484.Curve
open Order TopologicalSpace Topology Q484.Geometry
open scoped ENat CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [AddCommGroup G]

def pointSums (X : Set G) : ℕ → Set G
  | 0 => {0}
  | n+1 => {z | ∃ x ∈ X, ∃ y ∈ pointSums X n, x + y = z}

theorem mem_pointSums (X : Set G) (n : ℕ) (z : G) :
    z ∈ pointSums X n ↔ ∃ f : Fin n → G, (∀ i, f i ∈ X) ∧ ∑ i, f i = z := by
  induction n generalizing z with
  | zero =>
    constructor
    · intro hz
      exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simpa using
        (show z = 0 from hz).symm⟩
    · rintro ⟨f,_,hf⟩
      change z = 0
      simpa using hf.symm
  | succ n ih =>
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      obtain ⟨f,hf,rfl⟩ := (ih y).mp hy
      refine ⟨Fin.cons x f,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hx
        | succ i => simpa using hf i
      · simp [Fin.sum_univ_succ]
    · rintro ⟨f,hf,rfl⟩
      exact ⟨f 0,hf 0,_,(ih _).mpr ⟨fun i => f i.succ,fun i => hf _,rfl⟩,
        (Fin.sum_univ_succ f).symm⟩

variable [TopologicalSpace G]

theorem pointSums_irreducible (X : Set G) (hi : IsIrreducible X)
    (tr : ∀ a : G, Continuous (fun b : G => a + b)) (n : ℕ) :
    IsIrreducible (pointSums X n) := by
  induction n with
  | zero => exact isIrreducible_singleton
  | succ n ih =>
    obtain ⟨a,ha⟩ := hi.nonempty
    obtain ⟨b,hb⟩ := ih.nonempty
    refine ⟨⟨a+b,a,ha,b,hb,rfl⟩,?_⟩
    intro U V hu hv
    rintro ⟨_,⟨x,hx,y,hy,rfl⟩,hu'⟩ ⟨_,⟨x',hx',y',hy',rfl⟩,hv'⟩
    obtain ⟨z,hz,hzu,hzv⟩ := ih.2 _ _ (hu.preimage (tr x)) (hv.preimage (tr x'))
      ⟨y,hy,hu'⟩ ⟨y',hy',hv'⟩
    change x + z ∈ U at hzu
    change x' + z ∈ V at hzv
    rw [add_comm] at hzu hzv
    obtain ⟨t,ht,htu,htv⟩ := hi.2 _ _ (hu.preimage (tr z)) (hv.preimage (tr z))
      ⟨x,hx,hzu⟩ ⟨x',hx',hzv⟩
    exact ⟨z+t,⟨t,ht,z,hz,add_comm _ _⟩,htu,htv⟩

private theorem sumStable (g : ℕ) (hd : topologicalKrullDim G ≤ (g : WithBot ℕ∞))
    (Y : ℕ → Set G) (hc : ∀ n, IsClosed (Y n)) (hi : ∀ n, IsIrreducible (Y n))
    (hm : ∀ n, Y n ⊆ Y (n+1)) : ∃ n ≤ g, Y n = Y (n+1) := by
  by_contra! bad
  let C (i : ℕ) : IrreducibleCloseds G := ⟨Y i,hi i,hc i⟩
  have lt (i : ℕ) (h : i ≤ g) : C i < C (i+1) := by
    refine lt_of_le_of_ne (show C i ≤ C (i+1) from hm i) ?_
    exact fun e => bad i h (congrArg (fun s : IrreducibleCloseds G => (s : Set G)) e)
  have low (n : ℕ) (hn : n ≤ g) : ¬ height (C (n+1)) ≤ (n : ℕ∞) := by
    induction n with
    | zero =>
      intro h
      have hh := (height_le_coe_iff (n := 0)).mp h _ (lt 0 hn)
      simp at hh
    | succ n ih =>
      intro h
      have hh := (height_le_coe_iff (n := n+1)).mp h _ (lt (n+1) hn)
      rw [Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (ENat.natCast_ne_top n)] at hh
      exact ih (by omega) hh
  apply low g le_rfl
  have h := (height_le_krullDim (C (g+1))).trans hd
  exact_mod_cast h

private theorem sumReverse (g : ℕ) (hd : topologicalKrullDim G ≤ (g : WithBot ℕ∞))
    (tr : ∀ a : G, Continuous (fun b : G => a + b))
    {S : Set G} (hc : IsClosed S) (hi : IsIrreducible S)
    (x : G) (hx : ∀ y ∈ S, x + y ∈ S) : ∀ y ∈ S, -x + y ∈ S := by
  let Y (i : ℕ) := (fun z : G => i • x + z) ⁻¹' S
  have hir (i : ℕ) : IsIrreducible (Y i) := by
    have e : Y i = (fun z : G => -(i • x) + z) '' S := by
      ext z
      constructor
      · intro hz
        exact ⟨i • x + z,hz,neg_add_cancel_left _ _⟩
      · rintro ⟨w,hw,rfl⟩
        change i • x + (-(i • x) + w) ∈ S
        simpa using hw
    rw [e]
    exact hi.image _ (tr _).continuousOn
  have hm (i : ℕ) : Y i ⊆ Y (i+1) := by
    intro z hz
    change (i+1) • x + z ∈ S
    rw [succ_nsmul,add_comm (i • x),add_assoc]
    exact hx _ hz
  obtain ⟨i,_,he⟩ := sumStable g hd Y (fun i => hc.preimage (tr _)) hir hm
  intro y hy
  have h : -((i+1) • x) + y ∈ Y i := by
    rw [he]
    change (i+1) • x + (-((i+1) • x) + y) ∈ S
    simpa using hy
  change i • x + (-((i+1) • x) + y) ∈ S at h
  rwa [succ_nsmul,show i • x + (-(i • x + x) + y) = -x + y by abel] at h

theorem sumDenseOfDim (X : Set G) (h0 : 0 ∈ X)
    (hg : Dense (AddSubgroup.closure X : Set G))
    (hi : ∀ n, IsIrreducible (pointSums X n))
    (tr : ∀ a : G, Continuous (fun b : G => a + b))
    (g : ℕ) (hd : topologicalKrullDim G ≤ (g : WithBot ℕ∞)) :
    Dense (pointSums X g) := by
  have hm' : Monotone (pointSums X) := monotone_nat_of_le_succ fun n y hy =>
    ⟨0,h0,y,hy,zero_add y⟩
  let Y (i : ℕ) := closure (pointSums X i)
  have hm : Monotone Y := fun _ _ h => closure_mono (hm' h)
  have hc (i : ℕ) : IsClosed (Y i) := isClosed_closure
  have hir (i : ℕ) : IsIrreducible (Y i) := isIrreducible_iff_closure.mpr (hi i)
  obtain ⟨n,hn,he⟩ := sumStable g hd Y hc hir (fun i => hm (Nat.le_succ i))
  let S := Y n
  let H : AddSubgroup G := {
    carrier := {x | ∀ y, x + y ∈ S ↔ y ∈ S}
    zero_mem' := by intro y; simp
    add_mem' := by
      intro a b ha hb y
      rw [add_assoc]
      exact (ha _).trans (hb _)
    neg_mem' := by
      intro a ha y
      simpa using (ha (-a + y)).symm }
  have sub : AddSubgroup.closure X ≤ H := by
    rw [AddSubgroup.closure_le]
    intro x hx
    have h : ∀ y ∈ S, x + y ∈ S := by
      intro y hy
      have sub' : pointSums X n ⊆ (fun z : G => x + z) ⁻¹' Y n := by
        rw [he]
        intro z hz
        exact subset_closure (show x + z ∈ pointSums X (n+1) from ⟨x,hx,z,hz,rfl⟩)
      exact closure_minimal sub' ((hc n).preimage (tr x)) hy
    intro y
    exact ⟨fun hy => by simpa using sumReverse g hd tr (hc n) (hir n) x h _ hy,h y⟩
  have incl : (AddSubgroup.closure X : Set G) ⊆ S := by
    intro x hx
    have hz : 0 ∈ S := subset_closure (hm' (Nat.zero_le n)
      (show (0 : G) ∈ pointSums X 0 from rfl))
    simpa using (sub hx 0).mpr hz
  intro x
  exact hm hn (closure_minimal incl (hc n) (hg x))

theorem sumDominant {k : Type} [Field k] [IsAlgClosed k] (A : AbelianVariety k)
    (X : Set A.points) (h0 : 0 ∈ X) (hg : Dense (AddSubgroup.closure X : Set A.points))
    (hc : ∀ n, IsClosed (pointSums X n)) (hi : ∀ n, IsIrreducible (pointSums X n))
    (g : ℕ) (hd : Module.finrank k (lieSpace A.variety (0 : A.points).toMul) ≤ g) :
    pointSums X g = Set.univ := by
  rw [← (hc g).closure_eq]
  apply Dense.closure_eq
  apply sumDenseOfDim X h0 hg hi (pointTranslation_continuous A.variety)
  have hs : IsInducing (fun x : A.points => pointSupport A.variety x.toMul) := ⟨rfl⟩
  refine hs.topologicalKrullDim_le.trans
    ((Q484.Local.closedGroupDimension A.variety (0 : A.points).toMul).trans ?_)
  exact_mod_cast hd

theorem pointSums_range {T : Type*} (f : T → G) (n : ℕ) :
    pointSums (Set.range f) n = Set.range (fun v : Fin n → T => ∑ i, f (v i)) := by
  ext z
  rw [mem_pointSums]
  constructor
  · rintro ⟨u,hu,rfl⟩
    change ∀ i, ∃ t, f t = u i at hu
    choose v hv using hu
    exact ⟨v,Finset.sum_congr rfl (fun i _ => hv i)⟩
  · rintro ⟨v,rfl⟩
    exact ⟨fun i => f (v i),fun i => ⟨v i,rfl⟩,rfl⟩

theorem sumDominant_dense {k : Type} [Field k] [IsAlgClosed k] (A : AbelianVariety k)
    {T : Type*} (f : T → A.points) (h0 : 0 ∈ Set.range f)
    (hg : Dense (AddSubgroup.closure (Set.range f) : Set A.points))
    (hi : IsIrreducible (Set.range f))
    (g : ℕ) (hd : Module.finrank k (lieSpace A.variety (0 : A.points).toMul) ≤ g) :
    Dense (Set.range (fun v : Fin g → T => ∑ i, f (v i))) := by
  rw [← pointSums_range]
  apply sumDenseOfDim _ h0 hg (pointSums_irreducible _ hi (pointTranslation_continuous A.variety))
    (pointTranslation_continuous A.variety)
  have hs : IsInducing (fun x : A.points => pointSupport A.variety x.toMul) := ⟨rfl⟩
  refine hs.topologicalKrullDim_le.trans
    ((Q484.Local.closedGroupDimension A.variety (0 : A.points).toMul).trans ?_)
  exact_mod_cast hd

theorem sumDominant_range {k : Type} [Field k] [IsAlgClosed k] (A : AbelianVariety k)
    {T : Type*} (f : T → A.points) (h0 : 0 ∈ Set.range f)
    (hg : Dense (AddSubgroup.closure (Set.range f) : Set A.points))
    (hc : ∀ n, IsClosed (Set.range (fun v : Fin n → T => ∑ i, f (v i))))
    (hi : IsIrreducible (Set.range f))
    (g : ℕ) (hd : Module.finrank k (lieSpace A.variety (0 : A.points).toMul) ≤ g) :
    Function.Surjective (fun v : Fin g → T => ∑ i, f (v i)) := by
  apply Set.range_eq_univ.mp
  exact (hc g).closure_eq.symm.trans (sumDominant_dense A f h0 hg hi g hd).closure_eq

end Q484.Curve
