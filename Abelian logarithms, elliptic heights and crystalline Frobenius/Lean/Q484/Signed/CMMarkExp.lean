import Q484.Signed.CMMarkPositive
import Q484.HeightGrid.MarkCombine

namespace Q484.HeightGrid
open MvPolynomial NumberField
noncomputable section
variable {I J F K X Y T : Type} [Field F] [NumberField F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d p n : ℕ} {A : ℝ}

private theorem cm_factorial_prod (f : ℕ) (l : List ℕ) :
    (l.map fun i => (f*i).factorial).prod ∣ (f*l.sum).factorial := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.sum_cons, Nat.mul_add]
    exact (mul_dvd_mul (dvd_refl _) ih).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem cm_factorial_length (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) :
    l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    rw [List.length_cons, List.sum_cons]
    omega

def MarkSeries.cmDivFactorial (P : MarkSeries I J F T) (n : ℕ) : MarkSeries I J F T where
  terms := P.terms
  jet h t := C ((n.factorial : F)⁻¹) * P.jet h t
  index := P.index

theorem MarkSeries.cmDivFactorial_integral (P : MarkSeries I J F T)
    (hi : P.layerIntegral c base N factor cut d p)
    (ho : ∀ h, ∀ t ∈ P.terms h, n ≤ h) :
    (P.cmDivFactorial n).layerIntegral c base N (factor+2) cut d p := by
  intro h hh t ht
  have hn := ho h t ht
  obtain ⟨l,k,u,v,hl,hs,hk,hu,hv,hc⟩ := hi h hh t ht
  have hclear : clearsGrid n.factorial
      (C ((n.factorial : F)⁻¹) : MvPolynomial (MarkParam I J) F) := by
    refine ⟨1, ?_⟩
    rw [← map_mul, mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), map_one, map_one]
  have hterm : (P.cmDivFactorial n).term c h t =
      C ((n.factorial : F)⁻¹) * P.term c h t := by
    simp only [MarkSeries.term, cmDivFactorial, mul_assoc]
  by_cases hz : h = 0
  · have hzn : n = 0 := by omega
    have hl0 : l = [] := List.length_eq_zero_iff.mp
      (by have := cm_factorial_length l hl; omega)
    subst l
    refine ⟨[], k, u, v, by simp, by simp, hk, hu, hv, ?_⟩
    rw [hterm]
    simpa [hzn] using hc
  refine ⟨[h], k, u, v, by intro i hi; rw [List.mem_singleton.mp hi]; omega,
    by simp, hk, hu, hv, ?_⟩
  rw [hterm]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.length_cons,
    List.length_nil, Nat.factorial_one, mul_one]
  apply (hclear.mul hc).dvd
  have hd := (mul_dvd_mul (cm_factorial_prod factor l)
    (dvd_refl l.length.factorial)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  have he := (mul_dvd_mul hd (dvd_refl n.factorial)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  have hm : factor*l.sum + l.length + n ≤ (factor+2)*h := by
    rw [Nat.add_mul]
    have hm₁ := Nat.mul_le_mul_left factor hs
    have := cm_factorial_length l hl
    omega
  obtain ⟨r,hr⟩ := he.trans (Nat.factorial_dvd_factorial hm)
  refine ⟨r, ?_⟩
  rw [hr]
  ac_rfl

theorem CMMarkPositive.divFactorial {M : Matrix X Y K}
    (hp : CMMarkPositive c φ R base N factor cut d p n A M) :
    MatrixExpansion c φ R base N (factor+2) cut d p (‖(n.factorial : K)⁻¹‖ * A)
      ((n.factorial : K)⁻¹ • M) := by
  obtain ⟨T,P,hs,hn,hg,hd,hi,ho⟩ := hp
  have he : φ (C ((n.factorial : F)⁻¹)) = (n.factorial : K)⁻¹ := by
    change (φ.comp C) ((n.factorial : F)⁻¹) = (n.factorial : K)⁻¹
    rw [map_inv₀, map_natCast]
  have hl (i j h) : φ (((P i j).cmDivFactorial n).layer c h) =
      (n.factorial : K)⁻¹ * φ ((P i j).layer c h) := by
    simp only [MarkSeries.layer, markedLayer, MarkSeries.cmDivFactorial, mul_assoc,
      ← Finset.mul_sum, map_mul, he]
  refine ⟨T,fun i j => (P i j).cmDivFactorial n, ?_, ?_, ?_, ?_,
    fun i j => (P i j).cmDivFactorial_integral (hi i j) (ho i j)⟩
  · intro i j
    simp only [hl, Matrix.smul_apply, smul_eq_mul]
    exact (hs i j).mul_left _
  · intro i j h
    rw [hl, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hn i j h) (norm_nonneg _)
  · intro i j h t ht
    simp only [MarkSeries.cmDivFactorial, map_mul, he, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg i j h t ht) (norm_nonneg _)
  · intro i j h hh t ht
    exact (totalDegree_mul (C ((n.factorial : F)⁻¹)) ((P i j).jet h t)).trans (by simpa using hd i j h hh t ht)

theorem CMMarkPositive.expTrunc [Nonempty (MarkParam I J)] [Fintype X] [DecidableEq X]
    {M : Matrix X X K} (hp : CMMarkPositive c φ R base N factor cut 0 0 1 A M)
    (hR : ∀ i, 0 ≤ R i) (hA : 0 ≤ A)
    (hfac : ∀ k : ℕ, A^k ≤ ‖(k.factorial : K)‖) (L : ℕ) :
    MatrixExpansion c φ R base N (factor+2) cut 0 0 1
      (∑ k ∈ Finset.range (L+1), (k.factorial : K)⁻¹ • M^k) := by
  refine MatrixExpansion.sum _ (fun k => ?_) zero_le_one
  have h := (hp.pow hR hA k).divFactorial
  simp only [Nat.mul_zero] at h
  refine h.mono le_rfl le_rfl ?_
  rw [norm_inv]
  exact (mul_le_mul_of_nonneg_left (hfac k) (by positivity)).trans_eq
    (inv_mul_cancel₀ (norm_ne_zero_iff.mpr (by exact_mod_cast Nat.factorial_ne_zero k)))

end
end Q484.HeightGrid

