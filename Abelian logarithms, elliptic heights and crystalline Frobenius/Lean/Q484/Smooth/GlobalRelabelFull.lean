import Q484.Smooth.GlobalRelabel
import Q484.Corners.LabelEquiv

namespace Q484.Smooth
open Q484.Compression Q484.Corners

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {d N : ℕ} [NeZero N]

private theorem fullSource (f : α → β) (t : α → Fin d)
    (c : ↥(allSelections α (β × Fin d))) (v : ↥c.val → Fin d)
    (h : coordinateSelection c v = (fullPair f t).val) :
    ∃ k : α → Fin d, (fullPair f k).val = c := by
  have hex (a : α) : ∃ j, (a,f a,j) ∈ c.val := by
    have ha : (a,f a,t a) ∈ (fullPair f t).val.val :=
      (mem_selectionGraph (fun b => (f b,t b)) a _).mpr rfl
    rw [← h] at ha
    unfold coordinateSelection at ha
    obtain ⟨⟨⟨a',b,j⟩,hi⟩,_,he⟩ := Finset.mem_map.mp ha
    change (a',b,v ⟨(a',b,j),hi⟩) = (a,f a,t a) at he
    have ea := (Prod.mk.inj he).1
    have eb := (Prod.mk.inj (Prod.mk.inj he).2).1
    subst a'
    subst b
    exact ⟨j,hi⟩
  choose k hk using hex
  refine ⟨k, Subtype.ext (Eq.symm ?_)⟩
  apply selectionGraph_maximal (fun a => (f a,k a)) ((mem_allSelections _).mp c.property)
  rintro ⟨a,b⟩ hb
  rw [← (mem_selectionGraph _ _ _).mp hb]
  exact hk a

set_option maxHeartbeats 2200000 in
theorem globalRelabel_full (κ : (ZMod N)ˣ) (g : Matrix (Fin d) (Fin d) (ZMod N))
    (l : ↥(allSelections α (β × Fin d)) → ZMod N) (f : α → β) (t : α → Fin d) :
    globalRelabel κ g l (fullPair f t).val =
      (κ : ZMod N) * (↑κ⁻¹ : ZMod N) ^ Fintype.card α *
        ∑ k : α → Fin d, (∏ a, g (t a) (k a)) * l (fullPair f k).val := by
  classical
  let F := fun k : α → Fin d => (fullPair f k).val
  have hinj : Function.Injective F := by
    intro k k' h
    have e : (fun a => (f a,k a)) = (fun a => (f a,k' a)) :=
      selectionGraph_injective (congrArg Subtype.val h)
    exact funext fun a => congrArg Prod.snd (congrFun e a)
  rw [globalRelabel, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image F)) (by
    intro c _ hc
    apply Finset.sum_eq_zero
    intro v _
    apply if_neg
    intro he
    obtain ⟨k,hk⟩ := fullSource f t c v he
    exact hc (Finset.mem_image.mpr ⟨k, Finset.mem_univ _,hk⟩)),
    Finset.sum_image hinj.injOn]
  refine Finset.sum_congr rfl fun k _ => ?_
  let c := F k
  let v₀ : ↥c.val → Fin d := fun i => t i.val.1
  have hv : coordinateSelection c v₀ = (fullPair f t).val := by
    apply Subtype.ext
    apply selectionGraph_maximal (fun a => (f a,t a))
      ((mem_allSelections _).mp (coordinateSelection c v₀).property)
    rintro ⟨a,b⟩ hb
    rw [← (mem_selectionGraph _ _ _).mp hb]
    let i : ↥c.val := ⟨(a,f a,k a), (mem_selectionGraph (fun x => (f x,k x)) a _).mpr rfl⟩
    unfold coordinateSelection
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  rw [Finset.sum_eq_single v₀]
  · rw [if_pos hv]
    have hp : (∏ i : ↥c.val, g (v₀ i) i.val.2.2) = ∏ a, g (t a) (k a) := by
      refine Eq.trans (Finset.prod_attach c.val (fun i => g (t i.1) i.2.2)) ?_
      change (∏ i ∈ selectionGraph (fun a => (f a,k a)), g (t i.1) i.2.2) = _
      rw [selectionGraph, Finset.prod_map]
      rfl
    have hc : (F k).val.card = Fintype.card α := by
      change (selectionGraph (fun a => (f a,k a))).card = _
      rw [selectionGraph, Finset.card_map, Finset.card_univ]
    rw [hc, hp]
    unfold F
    ring
  · intro v _ hn
    apply if_neg
    intro he
    apply hn
    funext i
    have hi : (f i.val.1,t i.val.1) = (i.val.2.1,v i) := by
      apply (mem_selectionGraph (fun a => (f a,t a)) _ _).mp
      change (i.val.1,i.val.2.1,v i) ∈ (fullPair f t).val.val
      rw [← he]
      unfold coordinateSelection
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact (congrArg Prod.snd hi).symm
  · simp

noncomputable def globalFullLabel (κ : (ZMod N)ˣ)
    (g : Matrix (Fin d) (Fin d) (ZMod N)) (l : (α → Fin d) → ZMod N)
    (t : α → Fin d) : ZMod N :=
  (κ : ZMod N) * (↑κ⁻¹ : ZMod N) ^ Fintype.card α *
    ∑ k : α → Fin d, (∏ a, g (t a) (k a)) * l k

theorem globalFullLabel_injective (κ : (ZMod N)ˣ)
    (g D : Matrix (Fin d) (Fin d) (ZMod N)) (hD : D * g = 1) :
    Function.Injective (globalFullLabel (α := α) κ g) := by
  classical
  have undo (l : (α → Fin d) → ZMod N) (t : α → Fin d) :
      (∑ v : α → Fin d, (∏ a, D (t a) (v a)) *
        (∑ k : α → Fin d, (∏ a, g (v a) (k a)) * l k)) = l t := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have inner (k : α → Fin d) :
        (∑ v : α → Fin d, (∏ a, D (t a) (v a)) * ∏ a, g (v a) (k a)) =
          if k = t then 1 else 0 := by
      simp only [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun a j => D (t a) j * g j (k a))]
      change (∏ a, (D * g) (t a) (k a)) = _
      rw [hD]
      by_cases hk : k = t
      · subst k
        simp
      · rw [if_neg hk]
        obtain ⟨a,ha⟩ := Function.ne_iff.mp hk
        exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [Matrix.one_apply, Ne.symm ha])
    simp_rw [← Finset.sum_mul, inner]
    simp
  intro l l' h
  have he (v : α → Fin d) :
      (∑ k : α → Fin d, (∏ a, g (v a) (k a)) * l k) =
       ∑ k : α → Fin d, (∏ a, g (v a) (k a)) * l' k :=
    (κ.isUnit.mul ((κ⁻¹).isUnit.pow (Fintype.card α))).mul_left_cancel (congrFun h v)
  funext t
  rw [← undo l t, ← undo l' t]
  exact Finset.sum_congr rfl fun v _ => congrArg (fun x => (∏ a, D (t a) (v a)) * x) (he v)

end Q484.Smooth
