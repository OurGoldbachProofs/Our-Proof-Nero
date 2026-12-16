import Mathlib

namespace Q484.Compression

open Finset

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- Scalar coordinates of the corner contraction, lines 637–655. -/
def cornerWeight (ρ : ι → R) (q c : Finset ι) : R :=
  if q ⊆ c then ∏ i ∈ c \ q, ρ i else 0

def cornerChange (s : Finset ι) (ρ : ι → R) (η : Finset ι → R)
    (q : Finset ι) : R :=
  ∑ c ∈ s.powerset, cornerWeight ρ q c * η c

theorem corner_full (s : Finset ι) (ρ : ι → R) (η : Finset ι → R) :
    cornerChange s ρ η s = η s := by
  unfold cornerChange
  rw [sum_eq_single_of_mem s (mem_powerset.mpr (Subset.refl s))]
  · simp [cornerWeight]
  · intro c hc hne
    have h : ¬ s ⊆ c := fun hsc => hne (Subset.antisymm (mem_powerset.mp hc) hsc)
    simp [cornerWeight, h]

theorem corner_eval (s : Finset ι) (ρ Δ : ι → R) (η : Finset ι → R) :
    (∑ c ∈ s.powerset, (∏ i ∈ c, (ρ i + Δ i)) * η c) =
      ∑ q ∈ s.powerset, (∏ i ∈ q, Δ i) * cornerChange s ρ η q := by
  unfold cornerChange
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl ?_
  intro c hc
  simp only [add_comm (ρ _) (Δ _), Finset.prod_add, Finset.sum_mul, mul_assoc]
  symm
  have hsub : c.powerset ⊆ s.powerset := fun _ h =>
    mem_powerset.mpr (Subset.trans (mem_powerset.mp h) (mem_powerset.mp hc))
  refine (Finset.sum_subset hsub ?_).symm.trans ?_
  · intro q _ hq
    simp [cornerWeight, show ¬ q ⊆ c from mt mem_powerset.mpr hq]
  · exact sum_congr rfl fun q hq => by simp [cornerWeight, mem_powerset.mp hq]

theorem corner_convolution (s : Finset ι) (ρ σ : ι → R) (q c : Finset ι)
    (hc : c ⊆ s) :
    (∑ t ∈ s.powerset, cornerWeight ρ q t * cornerWeight σ t c) =
      cornerWeight (ρ + σ) q c := by
  by_cases hqc : q ⊆ c
  · rw [show cornerWeight (ρ + σ) q c = ∏ i ∈ c \ q, (ρ + σ) i by
      simp only [cornerWeight, if_pos hqc]]
    simp only [Pi.add_apply, Finset.prod_add]
    let mid := s.powerset.filter fun t => q ⊆ t ∧ t ⊆ c
    have hm (t : Finset ι) : t ∈ mid ↔ t ⊆ s ∧ q ⊆ t ∧ t ⊆ c := by
      simp [mid]
    symm
    calc
      _ = ∑ t ∈ mid, cornerWeight ρ q t * cornerWeight σ t c := by
        refine Finset.sum_bij (fun u _ => q ∪ u) ?_ ?_ ?_ ?_
        · intro u hu
          have := mem_powerset.mp hu
          rw [hm]
          grind
        · intro u hu v hv huv
          have := mem_powerset.mp hu
          have hvc := mem_powerset.mp hv
          ext i
          constructor
          · intro hi
            have hi' : i ∈ q ∪ v := huv ▸ mem_union.mpr (Or.inr hi : i ∈ q ∨ i ∈ u)
            exact (mem_union.mp hi').resolve_left (mem_sdiff.mp (this hi)).2
          · intro hi
            have hi' : i ∈ q ∪ u := huv.symm ▸ mem_union.mpr (Or.inr hi : i ∈ q ∨ i ∈ v)
            exact (mem_union.mp hi').resolve_left (mem_sdiff.mp (hvc hi)).2
        · intro t ht
          rw [hm] at ht
          refine ⟨t \ q, mem_powerset.mpr ?_, ?_⟩ <;> grind
        · intro u hu
          have := mem_powerset.mp hu
          have h₁ : q ⊆ q ∪ u := by grind
          have h₂ : q ∪ u ⊆ c := by grind
          have h₃ : (q ∪ u) \ q = u := by grind
          have h₄ : c \ (q ∪ u) = (c \ q) \ u := by grind
          simp only [cornerWeight, if_pos h₁, if_pos h₂, h₃, h₄]
      _ = _ := by
        refine sum_subset (filter_subset _ _) ?_
        intro t ht h
        rw [hm] at h
        by_cases hqt : q ⊆ t
        · have htc : ¬ t ⊆ c := fun htc => h ⟨mem_powerset.mp ht, hqt, htc⟩
          simp [cornerWeight, htc]
        · simp [cornerWeight, hqt]
  · rw [show cornerWeight (ρ + σ) q c = 0 by simp [cornerWeight, hqc]]
    refine sum_eq_zero ?_
    intro t _
    by_cases hqt : q ⊆ t
    · have htc : ¬ t ⊆ c := fun htc => hqc (Subset.trans hqt htc)
      simp [cornerWeight, htc]
    · simp [cornerWeight, hqt]

theorem corner_inverse (s : Finset ι) (ρ : ι → R) (η : Finset ι → R)
    (q : Finset ι) (hq : q ⊆ s) :
    cornerChange s (-ρ) (cornerChange s ρ η) q = η q := by
  unfold cornerChange
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  rw [sum_eq_single_of_mem q (mem_powerset.mpr hq)]
  · rw [corner_convolution s (-ρ) ρ q q hq]
    simp [cornerWeight]
  · intro c hc hne
    rw [corner_convolution s (-ρ) ρ q c (mem_powerset.mp hc), neg_add_cancel]
    by_cases hqc : q ⊆ c
    · have h : (c \ q).Nonempty := by
        by_contra hempty
        apply hne
        exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp
          (not_nonempty_iff_eq_empty.mp hempty)) hqc
      obtain ⟨i, hi⟩ := h
      rw [cornerWeight, if_pos hqc, Finset.prod_eq_zero hi (by simp), zero_mul]
    · simp [cornerWeight, hqc]

/-- Label permutations are computed on the coordinates indexed by subsets of the box. -/
def cornerLabels (s : Finset ι) (ρ : ι → R)
    (η : {q : Finset ι // q ⊆ s} → R) (q : {q : Finset ι // q ⊆ s}) : R :=
  cornerChange s ρ (fun c => if h : c ⊆ s then η ⟨c, h⟩ else 0) q.val

theorem cornerLabels_leftInverse (s : Finset ι) (ρ : ι → R) :
    Function.LeftInverse (cornerLabels s (-ρ)) (cornerLabels s ρ) := by
  intro η
  funext q
  let extη := fun c : Finset ι => if h : c ⊆ s then η ⟨c, h⟩ else 0
  calc
    _ = cornerChange s (-ρ) (cornerChange s ρ extη) q.val := by
      unfold cornerLabels cornerChange
      refine sum_congr rfl ?_
      intro c hc
      simp only [dif_pos (mem_powerset.mp hc), extη]
    _ = extη q.val := corner_inverse s ρ extη q.val q.property
    _ = η q := by simp [extη, q.property]

def cornerPermutation (s : Finset ι) (ρ : ι → R) :
    Equiv.Perm ({q : Finset ι // q ⊆ s} → R) where
  toFun := cornerLabels s ρ
  invFun := cornerLabels s (-ρ)
  left_inv := cornerLabels_leftInverse s ρ
  right_inv := by
    simpa only [neg_neg, Function.LeftInverse, Function.RightInverse] using
      cornerLabels_leftInverse s (-ρ)

end Q484.Compression
