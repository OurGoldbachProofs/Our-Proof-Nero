import Q484.Local.DiscCollapseCoeff
import Q484.Local.DiscExpansion

namespace Q484.Local
open MvPolynomial

theorem discFubini {n l : ℕ} {F : Type} [NormedField F]
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F) (v : Fin n → F)
    (P : (Fin l → ℕ) → F) (j : Fin l → ℕ) {value : F}
    (hs : Summable (fun p : (Fin l → ℕ) × (Fin n → ℕ) =>
      P p.1 * (∏ i, discAtIdentity h x v i ^ p.1 i).coeff (discIndex j p.2) *
        ∏ u, v u ^ p.2 u))
    (ht : HasSum (fun k => P k * (∏ i, (X i + C (discOffset h x v i)) ^ k i).coeff
      (Finsupp.equivFunOnFinite.symm j)) value) :
    HasSum (fun a => discExpansion h x v P j a * ∏ u, v u ^ a u) value := by
  classical
  let f := fun p : (Fin l → ℕ) × (Fin n → ℕ) =>
    P p.1 * (∏ i, discAtIdentity h x v i ^ p.1 i).coeff (discIndex j p.2) *
      ∏ u, v u ^ p.2 u
  have rows (k : Fin l → ℕ) : HasSum (fun a => f (k,a))
      (P k * (∏ i, (X i + C (discOffset h x v i)) ^ k i).coeff
        (Finsupp.equivFunOnFinite.symm j)) := by
    let q := ∏ i, discAtIdentity h x v i ^ k i
    rw [← discCollapse_prod h x v k, discCollapse_coeff, Finset.mul_sum]
    simp only [← mul_assoc]
    change HasSum (fun a => f (k,a)) (∑ a ∈ discIndices n q.totalDegree, f (k,a))
    apply hasSum_sum_of_ne_finset_zero
    intro a ha
    have hz : q.coeff (discIndex j a) = 0 := by
      by_contra hn
      have hd : (discIndex j a).degree ≤ q.totalDegree :=
        le_totalDegree (mem_support_iff.mpr hn)
      rw [discIndex_degree] at hd
      exact ha ((mem_discIndices _ _ _).mpr (by omega))
    change P k * q.coeff (discIndex j a) * _ = 0
    rw [hz, mul_zero, zero_mul]
  have cols (a : Fin n → ℕ) : HasSum (fun k => f (k,a))
      (discExpansion h x v P j a * ∏ u, v u ^ a u) := by
    rw [discExpansion, Finset.sum_mul]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    rw [mem_discIndices] at hk
    simp only [f, discOrder h x v k j a (lt_of_not_ge hk), mul_zero, zero_mul]
  obtain ⟨s, hsum⟩ : Summable f := hs
  have he : s = value := (hsum.prod_fiberwise rows).unique ht
  subst s
  have swap : HasSum (fun p : (Fin n → ℕ) × (Fin l → ℕ) => f (p.2,p.1)) value :=
    (Equiv.prodComm _ _).hasSum_iff.mpr hsum
  exact swap.prod_fiberwise cols

end Q484.Local
