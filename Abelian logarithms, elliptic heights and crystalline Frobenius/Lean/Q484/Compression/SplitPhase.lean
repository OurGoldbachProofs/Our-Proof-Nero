import Q484.Compression.RetainedAction
import Q484.Compression.BoxCount

namespace Q484.Compression
open MvPolynomial Q484.Smooth

variable {σ : Type*} [DecidableEq σ] (full : Finset σ) (p q : MvPolynomial σ ℂ)
    (hp : ∀ a ∈ p.support, ∀ x ∉ full, a x = 0)
    (hq : ∀ b ∈ q.support, ∀ x ∈ full, b x = 0)

include hp hq

theorem split_mul_coeff (d : σ →₀ ℕ) :
    (p * q).coeff d = p.coeff (d.filter (· ∈ full)) * q.coeff (d.filter (· ∉ full)) := by
  classical
  rw [MvPolynomial.coeff_mul]
  have hd : d.filter (· ∈ full) + d.filter (· ∉ full) = d := by
    ext x
    by_cases h : x ∈ full <;> simp [Finsupp.filter_apply, h]
  refine Finset.sum_eq_single_of_mem (d.filter (· ∈ full), d.filter (· ∉ full))
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr hd) ?_
  rintro ⟨a,b⟩ hab hne
  by_cases ha : a ∈ p.support
  · by_cases hb : b ∈ q.support
    · exfalso
      apply hne
      have he : a + b = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [← he]
      apply Prod.ext
      · apply Finsupp.ext
        intro x
        by_cases h : x ∈ full
        · simp [Finsupp.filter_apply, h, hq b hb x h]
        · simp [Finsupp.filter_apply, h, hp a ha x h]
      · apply Finsupp.ext
        intro x
        by_cases h : x ∈ full
        · simp [Finsupp.filter_apply, h, hq b hb x h]
        · simp [Finsupp.filter_apply, h, hp a ha x h]
    · have hz : q.coeff b = 0 := Finsupp.notMem_support_iff.mp hb
      simp [hz]
  · have hz : p.coeff a = 0 := Finsupp.notMem_support_iff.mp ha
    simp [hz]

variable [Fintype σ] (m J : ℕ)

theorem split_retained_entry (a b : RetainedBox full m J) :
    properRestriction (fun u : ExponentBox full m (J + full.card * (m-1)) =>
        blockDegree fullᶜ u.val) J
      (polyMatrix ExponentBox.val (polyMul (p * q))) a b =
      if b.val.val ≤ a.val.val then
        p.coeff ((a.val.val - b.val.val).filter (· ∈ full)) *
          q.coeff ((a.val.val - b.val.val).filter (· ∉ full)) else 0 := by
  rw [retained_mul_coeff, split_mul_coeff full p q hp hq]

omit hp hq in
theorem retained_le_iff (a b : RetainedBox full m J) :
    b.val.val ≤ a.val.val ↔
      (retainedBoxEquiv full m J b).1 ≤ (retainedBoxEquiv full m J a).1 ∧
      (retainedBoxEquiv full m J b).2.val ≤ (retainedBoxEquiv full m J a).2.val := by
  let u := (Finset.equivFin fullᶜ).symm
  constructor
  · intro h
    exact ⟨fun i => h i.val, fun j => h (u j).val⟩
  · rintro ⟨h,k⟩ x
    by_cases hx : x ∈ full
    · exact h ⟨x,hx⟩
    · obtain ⟨j,hj⟩ := u.surjective ⟨x,Finset.mem_compl.mpr hx⟩
      have ht : b.val.val (u j).val ≤ a.val.val (u j).val := k j
      rw [hj] at ht
      exact ht

noncomputable def properExponent (v : Fin (fullᶜ).card → ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x =>
    if h : x ∈ fullᶜ then v (Finset.equivFin fullᶜ ⟨x,h⟩) else 0

theorem split_phase_entry (w : ↥full → ℕ → ℂ)
    (hw : ∀ d : σ →₀ ℕ, d.degree < J + full.card * (m-1) → p.coeff (d.filter (· ∈ full)) = ∏ x : ↥full, w x (d x.val))
    (a b : RetainedBox full m J) :
    properRestriction (fun u : ExponentBox full m (J + full.card * (m-1)) =>
        blockDegree fullᶜ u.val) J
      (polyMatrix ExponentBox.val (polyMul (p * q))) a b =
      let A := retainedBoxEquiv full m J a
      let B := retainedBoxEquiv full m J b
      (if B.1 ≤ A.1 then ∏ x : ↥full, w x ((A.1 x).val - (B.1 x).val) else 0) *
      (if B.2.val ≤ A.2.val then q.coeff (properExponent full (A.2.val - B.2.val)) else 0) := by
  let u := Finset.equivFin fullᶜ
  have he : (a.val.val - b.val.val).filter (· ∉ full) =
      properExponent full ((retainedBoxEquiv full m J a).2.val -
        (retainedBoxEquiv full m J b).2.val) := by
    apply Finsupp.ext
    intro x
    by_cases h : x ∈ fullᶜ
    · have ht := Finset.mem_compl.mp h
      rw [Finsupp.filter_apply, ite_eq_left ht]
      change a.val.val x - b.val.val x =
        (Finsupp.equivFunOnFinite.symm (fun y =>
          if hy : y ∈ fullᶜ then a.val.val (u.symm (u ⟨y,hy⟩)).val -
            b.val.val (u.symm (u ⟨y,hy⟩)).val else 0)) x
      simp [ht]
    · simp [properExponent, Finsupp.filter_apply, h, show x ∈ full by simpa using h]
  have hdeg : (a.val.val - b.val.val).degree < J + full.card * (m-1) := by
    apply lt_of_le_of_lt _ a.val.degree_lt
    let u := a.val.val - b.val.val
    have hu : u ≤ a.val.val := tsub_le_self
    change (∑ x ∈ u.support, u x) ≤ ∑ x ∈ a.val.val.support, a.val.val x
    refine (Finset.sum_le_sum (s := u.support) (fun x _ => hu x)).trans ?_
    apply Finset.sum_le_sum_of_subset
    intro x hx
    exact Finsupp.mem_support_iff.mpr
      (Nat.ne_of_gt ((Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)).trans_le (hu x)))
  rw [split_retained_entry full p q hp hq, hw _ hdeg, he]
  by_cases h : b.val.val ≤ a.val.val
  · obtain ⟨h1,h2⟩ := (retained_le_iff full m J a b).mp h
    simp only [h,h1,h2,↓reduceIte]
    <;> rfl
  · have hn := mt (retained_le_iff full m J a b).mpr h
    by_cases h1 : (retainedBoxEquiv full m J b).1 ≤ (retainedBoxEquiv full m J a).1
    · have h2 : ¬ (retainedBoxEquiv full m J b).2.val ≤ (retainedBoxEquiv full m J a).2.val := fun hh => hn ⟨h1,hh⟩
      simp only [h,h1,h2,↓reduceIte,mul_zero]
    · simp only [h,h1,↓reduceIte,zero_mul]

end Q484.Compression



