import Q484.Local.WaveShear
import Q484.Criterion.FactorDegree

namespace Q484.Local
open NumberField MvPolynomial Q484.Criterion

variable {F K I V Ξ : Type} [Field F] [NumberField F] [NormedField K] [Fintype I]
    (ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖) (σ : F →+* K)
    (l : FinitePlace F) (hl : ∀ a, ‖σ a‖ ≤ max 1 (l a))
    (π : Equiv.Perm I) (raw : Ξ → Matrix I I (MvPolynomial V F)) (corr : Matrix I I F)
    (x : V → K)

include ultra in
private theorem receivingProductCore (X : ℝ) (hx : ∀ i, ‖x i‖ ≤ X)
    (degree : ℕ) (hd : ∀ u i j, (raw u i j).totalDegree ≤ degree)
    (Z L : ℝ) (hz : 0 ≤ Z)
    (hf : ∀ u i j (d : V →₀ ℕ),
      ‖σ ((((raw u).map (fun p => p.coeff d)) * corr : Matrix I I F) i j)‖ ≤ Z)
    (hbound : Z *
      (max 1 X)^degree ≤ (2:ℝ)^L) (u : Ξ) (i j : I) :
    ‖((((waveShear π (raw u)).map (MvPolynomial.map σ)).map (eval x)) *
      (waveShear π corr).map σ) i j‖ ≤ (2:ℝ)^L := by
  classical
  let P := (waveShear π (raw u) * (waveShear π corr).map C : Matrix I I (MvPolynomial V F)) i j
  have he : ((((waveShear π (raw u)).map (MvPolynomial.map σ)).map (eval x)) *
      (waveShear π corr).map σ) i j = eval x (MvPolynomial.map σ P) := by
    simp only [P, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, map_C, eval_C]
  rw [he]
  have hp : P.totalDegree ≤ degree :=
    factorDegree (waveShear π (raw u)) (waveShear π corr)
      (fun i j => hd u (π i) (π j)) i j
  have hcoeff (d : V →₀ ℕ) : P.coeff d =
      ((raw u).map (fun p => p.coeff d) * corr) (π i) (π j) := by
    change ((waveShear π (raw u) * (waveShear π corr).map C : Matrix I I (MvPolynomial V F)).map
      (fun p => p.coeff d)) i j = _
    rw [factorCoeff, waveShear_coeff]
    rfl
  rw [MvPolynomial.eval_eq]
  let Q := MvPolynomial.map σ P
  let term := fun d : V →₀ ℕ => Q.coeff d * ∏ a ∈ d.support, x a ^ d a
  have ht (d : V →₀ ℕ) (h : d ∈ Q.support) : ‖term d‖ ≤ (2:ℝ)^L := by
    have hd' : ∑ a ∈ d.support, d a ≤ degree :=
      (le_totalDegree (show d ∈ P.support by simpa only [Q, support_map_of_injective P σ.injective] using h)).trans hp
    unfold term Q
    rw [norm_mul, coeff_map, hcoeff, norm_prod]
    refine le_trans (mul_le_mul (hf u (π i) (π j) d)
      ?_ (by positivity) hz) hbound
    refine le_trans ?_ (pow_le_pow_right₀ (le_max_left (1:ℝ) X) hd')
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hx a).trans (le_max_right _ _)) _
  suffices ∀ s : Finset (V →₀ ℕ), s ⊆ Q.support → ‖∑ d ∈ s, term d‖ ≤ (2:ℝ)^L from
    this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; rw [Finset.sum_empty,norm_zero]; positivity
  | @insert d s h ih =>
    intro sub
    rw [Finset.sum_insert h]
    exact (ultra _ _).trans (max_le (ht d (sub (Finset.mem_insert_self _ _)))
      (ih ((Finset.subset_insert _ _).trans sub)))

include ultra hl in
theorem receivingProductRadius (X : ℝ) (hx : ∀ i, ‖x i‖ ≤ X)
    (degree : ℕ) (hd : ∀ u i j, (raw u i j).totalDegree ≤ degree)
    (B t c : ℕ) (b : FinitePlace F → ℝ) (L : ℝ)
    (hf : ∀ (w : FinitePlace F) u i j (d : V →₀ ℕ),
      w ((((raw u).map (fun p => p.coeff d)) * corr : Matrix I I F) i j) ≤
        max (w ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b w * (w ((t.factorial : F) ^ c))⁻¹))
    (hbound : max 1 (max (l ((2:F)^B))⁻¹ ((2:ℝ)^b l * (l ((t.factorial:F)^c))⁻¹)) *
      (max 1 X)^degree ≤ (2:ℝ)^L) (u : Ξ) (i j : I) :
    ‖((((waveShear π (raw u)).map (MvPolynomial.map σ)).map (eval x)) *
      (waveShear π corr).map σ) i j‖ ≤ (2:ℝ)^L := by
  refine receivingProductCore ultra σ π raw corr x X hx degree hd _ L ?_ ?_ hbound u i j
  · exact le_trans zero_le_one (le_max_left _ _)
  · intro v r s d
    exact (hl _).trans (max_le_max le_rfl (hf l v r s d))

include ultra in
theorem receivingProductScaled (q : ℝ) (hq : 0 < q)
    (hscale : ∀ a, l a = ‖σ a‖ ^ q)
    (π : Equiv.Perm I) (raw : Ξ → Matrix I I (MvPolynomial V F)) (corr : Matrix I I F)
    (x : V → K) (X : ℝ) (hx : ∀ i, ‖x i‖ ≤ X)
    (degree : ℕ) (hd : ∀ u i j, (raw u i j).totalDegree ≤ degree)
    (B t c : ℕ) (b : FinitePlace F → ℝ) (L : ℝ)
    (hf : ∀ (w : FinitePlace F) u i j (d : V →₀ ℕ),
      w ((((raw u).map (fun p => p.coeff d)) * corr : Matrix I I F) i j) ≤
        max (w ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b w * (w ((t.factorial : F) ^ c))⁻¹))
    (hbound : max 1 (max ‖σ ((2:F)^B)‖⁻¹ ((2:ℝ)^(b l / q) * ‖σ ((t.factorial:F)^c)‖⁻¹)) *
      (max 1 X)^degree ≤ (2:ℝ)^L) (u : Ξ) (i j : I) :
    ‖((((waveShear π (raw u)).map (MvPolynomial.map σ)).map (eval x)) *
      (waveShear π corr).map σ) i j‖ ≤ (2:ℝ)^L := by
  refine receivingProductCore ultra σ π raw corr x X hx degree hd _ L ?_ ?_ hbound u i j
  · exact le_trans zero_le_one (le_max_left _ _)
  · intro v r s d
    apply le_max_of_le_right
    rcases le_max_iff.mp (hf l v r s d) with h | h
    · apply le_max_of_le_left
      apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hq).mp
      rw [← hscale, Real.inv_rpow (norm_nonneg _), ← hscale]
      exact h
    · apply le_max_of_le_right
      apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hq).mp
      rw [← hscale, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (norm_nonneg _), ← hscale,
        ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), div_mul_cancel₀ _ hq.ne']
      exact h

include ultra hl in
theorem receivingProduct (hx : ∀ i, ‖x i‖ ≤ 1)
    (B t c : ℕ) (b : FinitePlace F → ℝ) (L : ℝ)
    (hf : ∀ (w : FinitePlace F) u i j (d : V →₀ ℕ),
      w ((((raw u).map (fun p => p.coeff d)) * corr : Matrix I I F) i j) ≤
        max (w ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b w * (w ((t.factorial : F) ^ c))⁻¹))
    (hbound : max 1 (max (l ((2:F)^B))⁻¹ ((2:ℝ)^b l * (l ((t.factorial:F)^c))⁻¹)) ≤ (2:ℝ)^L)
    (u : Ξ) (i j : I) :
    ‖((((waveShear π (raw u)).map (MvPolynomial.map σ)).map (eval x)) *
      (waveShear π corr).map σ) i j‖ ≤ (2:ℝ)^L := by
  classical
  let degree := Finset.univ.sup fun p : I × I => (raw u p.1 p.2).totalDegree
  exact receivingProductRadius ultra σ l hl π (fun _ : Unit => raw u) corr x 1 hx degree
    (fun _ i j => Finset.le_sup (f := fun p : I × I => (raw u p.1 p.2).totalDegree)
      (Finset.mem_univ (i,j))) B t c b L (fun w _ => hf w u) (by simpa using hbound) () i j

end Q484.Local
