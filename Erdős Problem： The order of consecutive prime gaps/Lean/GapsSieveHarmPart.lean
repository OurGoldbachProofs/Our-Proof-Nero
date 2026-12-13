import Mathlib

open Finset
namespace Gaps.Sieve

theorem unique_squarefree_part {n W : ℕ} (hn : 0 < n) (hW : 0 < W) :
    ∃! d : ℕ, 0 < d ∧ Squarefree d ∧ d.Coprime W ∧ d ∣ n ∧
      (n/d).primeFactors ⊆ (d*W).primeFactors := by
  let d := ∏ p ∈ n.primeFactors \ W.primeFactors, p
  have fac : d.primeFactors = n.primeFactors \ W.primeFactors :=
    Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1)
  have sq := Nat.squarefree_prod_primeFactors d
  rw [fac] at sq
  change Squarefree d at sq
  have dvd : d ∣ n := by
    rw [← Nat.prod_primeFactors_of_squarefree sq, Nat.prod_primeFactors_dvd_iff hn.ne', fac]
    exact sdiff_subset
  refine ⟨d,⟨Nat.pos_of_ne_zero sq.ne_zero,sq,?_,dvd,?_⟩,?_⟩
  · rw [← Nat.disjoint_primeFactors sq.ne_zero hW.ne', fac]
    exact disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  · rw [Nat.primeFactors_mul sq.ne_zero hW.ne', fac]
    intro p hp
    have h := Nat.primeFactors_mono (Nat.div_dvd_of_dvd dvd) hn.ne' hp
    by_cases hw : p ∈ W.primeFactors
    · exact mem_union.mpr (Or.inr hw)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨h,hw⟩))
  · rintro e ⟨he,esq,ec,ed,sub⟩
    suffices e.primeFactors = n.primeFactors \ W.primeFactors by
      rw [← Nat.prod_primeFactors_of_squarefree esq,this]
    rw [Nat.primeFactors_mul he.ne' hW.ne'] at sub
    ext p
    rw [mem_sdiff]
    refine ⟨fun hp => ⟨Nat.primeFactors_mono ed hn.ne' hp,
      disjoint_left.mp ec.disjoint_primeFactors hp⟩,?_⟩
    rintro ⟨hp,hw⟩
    have eq : n.primeFactors = e.primeFactors ∪ (n/e).primeFactors := by
      rw [← Nat.primeFactors_mul he.ne' (Nat.div_pos (Nat.le_of_dvd hn ed) he).ne',
        Nat.mul_div_cancel' ed]
    rw [eq] at hp
    exact (mem_union.mp hp).elim id fun h => (mem_union.mp (sub h)).resolve_right hw

#print axioms unique_squarefree_part

theorem partition_sum {W X T : ℕ} (hW : 0 < W) (hXT : X ≤ T) :
    (∑ n ∈ Finset.Icc 1 X, (n:ℝ)⁻¹) ≤
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => Squarefree d ∧ d.Coprime W),
        (d:ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 T, if d*m ≤ T ∧ m.primeFactors ⊆ (d*W).primeFactors
          then (m:ℝ)⁻¹ else 0) ∧
    (∑ d ∈ (Finset.Icc 1 X).filter (fun d => Squarefree d ∧ d.Coprime W),
        (d:ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 T, if d*m ≤ T ∧ m.primeFactors ⊆ (d*W).primeFactors
          then (m:ℝ)⁻¹ else 0) ≤ ∑ n ∈ Finset.Icc 1 T, (n:ℝ)⁻¹ := by
  let S := (Icc 1 X).filter fun d => Squarefree d ∧ d.Coprime W
  let P := (S ×ˢ Icc 1 T).filter fun a => a.1*a.2 ≤ T ∧
    a.2.primeFactors ⊆ (a.1*W).primeFactors
  let f := fun a : ℕ × ℕ => a.1 * a.2
  have mem : ∀ a ∈ P, f a ∈ Icc 1 T ∧ 0 < a.1 ∧ Squarefree a.1 ∧
      a.1.Coprime W ∧ a.1 ∣ f a ∧ ((f a)/a.1).primeFactors ⊆ (a.1*W).primeFactors := by
    intro a ha
    obtain ⟨h,hT,hsub⟩ := mem_filter.mp ha
    obtain ⟨hd,hm⟩ := mem_product.mp h
    obtain ⟨hi,hs,hc⟩ := mem_filter.mp hd
    have hp : 0 < a.1 := (mem_Icc.mp hi).1
    have hq : 0 < a.2 := (mem_Icc.mp hm).1
    refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hq,hT⟩,hp,hs,hc,dvd_mul_right _ _,?_⟩
    simpa only [f,Nat.mul_div_cancel_left _ hp] using hsub
  have inj : Set.InjOn f ↑P := by
    intro a ha b hb e
    obtain ⟨hi,h⟩ := mem a ha
    have g := (mem b hb).2
    rw [← e] at g
    have he := (unique_squarefree_part (mem_Icc.mp hi).1 hW).unique h g
    apply Prod.ext he
    change a.1 * a.2 = b.1 * b.2 at e
    rw [← he] at e
    exact Nat.mul_left_cancel h.1 e
  have left : Icc 1 X ⊆ P.image f := by
    intro n hn
    obtain ⟨hn,hx⟩ := mem_Icc.mp hn
    obtain ⟨d,⟨hd,hs,hc,hdiv,hsub⟩,_⟩ := unique_squarefree_part hn hW
    have eq := Nat.mul_div_cancel' hdiv
    have hd' := Nat.le_of_dvd hn hdiv
    refine mem_image.mpr ⟨(d,n/d),?_,eq⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hd,hd'.trans hx⟩,hs,hc⟩,mem_Icc.mpr ⟨Nat.div_pos hd' hd,
        (Nat.div_le_self _ _).trans (hx.trans hXT)⟩⟩,eq.le.trans (hx.trans hXT),hsub⟩
  have right : P.image f ⊆ Icc 1 T := by
    intro n hn
    obtain ⟨a,h,rfl⟩ := mem_image.mp hn
    exact (mem a h).1
  have eq : (∑ n ∈ P.image f, (n:ℝ)⁻¹) =
      (∑ d ∈ S, (d:ℝ)⁻¹ * ∑ m ∈ Icc 1 T, if d*m ≤ T ∧ m.primeFactors ⊆ (d*W).primeFactors
          then (m:ℝ)⁻¹ else 0) := by
    rw [sum_image inj]
    unfold P
    rw [sum_filter,sum_product]
    simp only [f,Nat.cast_mul,mul_inv,Finset.mul_sum,mul_ite,mul_zero]
  rw [← eq]
  exact ⟨sum_le_sum_of_subset_of_nonneg left (fun _ _ _ => by positivity),
    sum_le_sum_of_subset_of_nonneg right (fun _ _ _ => by positivity)⟩

#print axioms partition_sum
end Gaps.Sieve
