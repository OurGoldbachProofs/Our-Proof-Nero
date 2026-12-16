import Q484.HeightGrid.MarkInverseMatrix

namespace Q484.HeightGrid
open MvPolynomial NumberField Q484.Crystal
variable {I J F K S T : Type} [Field F] [NumberField F] [NormedField K]
variable {L base₁ base₂ N : ℕ}
variable [CompleteSpace K] [IsUltrametricDist K]

theorem xiSmall_integral_combined
    (i : I) (ξ : MarkParam I J) (a : Fin (L+1) → F) (c : I → F)
    (hx : ∀ j, ∃ z : 𝓞 F,
      ((base₁^(j.val+1) * j.val.factorial * N^(j.val) : ℕ) : F) * a j = algebraMap (𝓞 F) F z)
    (hc : ∃ z : 𝓞 F, (base₂ : F) * c i = algebraMap (𝓞 F) F z)
    (factor cut : ℕ) (hf : 1 ≤ factor)
    (hξ : clearsGrid 1 (smallCoordinate c ξ)) :
    (xiSmall i ξ a).layerIntegral c (base₁*base₂) N factor cut 0 0 := by
  intro h _ b hb
  rcases b with ⟨n,w⟩
  have hw := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).2
  have he : n+1 + (∑ j, (w j).val) = h := hw
  have hprod (s : Finset (Fin n)) :
      clearsGrid (base₁^((∑ j ∈ s, (w j).val) + s.card) *
        (∑ j ∈ s, (w j).val).factorial * N^((∑ j ∈ s, (w j).val)))
        (C (∏ j ∈ s, a (w j)) : MvPolynomial (MarkParam I J) F) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert j s hj ih =>
      have hh : clearsGrid (base₁^((w j).val+1) * (w j).val.factorial * N^((w j).val))
          (C (a (w j)) : MvPolynomial (MarkParam I J) F) := by
        obtain ⟨z,hz⟩ := hx (w j)
        exact ⟨C z, by rw [← map_mul, hz, map_C]⟩
      rw [Finset.prod_insert hj, map_mul, Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
      apply (hh.mul ih).dvd
      obtain ⟨r,hr⟩ := Nat.factorial_mul_factorial_dvd_factorial_add (w j).val (∑ b ∈ s, (w b).val)
      refine ⟨r, ?_⟩
      rw [hr]
      simp only [pow_add]
      ac_rfl
  have hconst : clearsGrid base₂ (C (c i) : MvPolynomial (MarkParam I J) F) := by
    obtain ⟨z,hz⟩ := hc
    exact ⟨C z, by rw [← map_mul, hz, map_C]⟩
  have hp := hprod Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hp

  refine ⟨[h], 0, h, (∑ j, (w j).val),
    by simp; omega, by simp, le_rfl, by omega, by omega, ?_⟩
  unfold MarkSeries.term
  rw [xiSmall_prod i ξ a (smallCoordinate c) w hw]
  have H := hp.neg.mul ((hconst.pow (n+1)).mul (hξ.pow (∑ j, (w j).val)))
  simp only [one_pow, mul_one] at H
  simp only [xiSmall, map_neg, smallCoordinate, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.length_cons, List.length_nil, Nat.factorial_zero, Nat.factorial_one, mul_one]
  apply H.dvd
  obtain ⟨r,hr⟩ := Nat.factorial_dvd_factorial
    (show (∑ j, (w j).val) ≤ factor*h from le_trans (by omega : (∑ j, (w j).val) ≤ h)
      (Nat.le_mul_of_pos_left h hf))
  have h₁ : base₁^h = base₁^((∑ j, (w j).val)+n)*base₁ := by
    rw [← pow_succ]
    congr 1
    omega
  have h₂ : base₂^h = base₂^(n+1)*base₂^(∑ j, (w j).val) := by
    rw [← pow_add, he]
  refine ⟨r * base₁ * base₂^(∑ j, (w j).val), ?_⟩
  rw [hr, mul_pow, h₁, h₂]
  ac_rfl

theorem MatrixExpansion.xiInverseCombined
    (i : S → T → I) (ξ : S → T → MarkIndex I J) (a : S → T → Fin (L+1) → F)
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (B : ℝ)
    (hx : ∀ s t j, ∃ z : 𝓞 F,
      ((base₁^(j.val+1) * j.val.factorial * N^(j.val) : ℕ) : F) * a s t j = algebraMap (𝓞 F) F z)
    (hc : ∀ s t, ∃ z : 𝓞 F, (base₂ : F) * c (i s t) = algebraMap (𝓞 F) F z)
    (factor cut : ℕ) (hf : 1 ≤ factor)
    (hR : ∀ j, 0 ≤ R j)
    (hξ : ∀ s t, ‖x (.inl (ξ s t))‖ ≤ R (.inl (ξ s t)) * (1/2))
    (ha : ∀ s t j, ‖σ (a s t j)‖ * (R (.inr (i s t)) * R (.inl (ξ s t))^j.val) ≤ 1)
    (hne : ∀ s t, σ (c (i s t)) ≠ 0)
    (hsmall : ∀ s t, ‖σ (c (i s t))‖ ≤ R (.inr (i s t)) * (1/2))
    (hB : ∀ s t, R (.inr (i s t)) ≤ B) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R (base₁*base₂) N factor cut 0 0 B
      (Matrix.of fun s t =>
        ((∑ j, σ (a s t j) * x (.inl (ξ s t)) ^ j.val) - (σ (c (i s t)))⁻¹)⁻¹) := by
  let P := fun s t => xiSmall (i s t) (.inl (ξ s t)) (a s t)
  let f := fun s t => xiSummand (fun j => σ (a s t j)) (x (.inl (ξ s t))) (σ (c (i s t)))
  have he (s t h) : ((eval x).comp (MvPolynomial.map σ)) ((P s t).layer c h) =
      xiRegroup (f s t) h :=
    xiSmall_layer _ _ _ _ _ _ (by simp [smallCoordinate]) _
  refine ⟨_,P,?_,?_,?_,?_,?_⟩
  · intro s t
    simp only [he]
    exact xiSummand_sum _ _ _ (hR _) (hR _) (hB s t) (hξ s t) (hsmall s t) (hne s t) (ha s t)
  · intro s t h
    rw [he]
    exact xiRegroup_norm _ ((hR _).trans (hB s t))
      (xiSummand_norm _ _ _ (hR _) (hR _) (hB s t) (hξ s t) (hsmall s t) (ha s t)) h
  · intro s t h b hb
    rcases b with ⟨n,w⟩
    have hw := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).2
    unfold P
    rw [xiSmall_prod _ _ _ R w hw]
    simp only [xiSmall, RingHom.comp_apply, map_C, eval_C, map_neg, map_prod,
      norm_neg, norm_prod]
    have hp := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun j _ => mul_nonneg (norm_nonneg (σ (a s t (w j))))
        (mul_nonneg (hR (.inr (i s t))) (pow_nonneg (hR (.inl (ξ s t))) (w j).val)))
      (fun j _ => ha s t (w j))
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, one_pow] at hp
    rw [pow_succ]
    convert (mul_le_of_le_one_left (hR (.inr (i s t))) hp).trans (hB s t) using 1 <;> ring
  · intro s t h _ b _
    simp only [P, xiSmall, totalDegree_C, le_refl]
  · intro s t
    exact xiSmall_integral_combined _ _ _ _ (hx s t) (hc s t) factor cut hf
      ⟨X (.inl (ξ s t)), by simp [smallCoordinate]⟩

end Q484.HeightGrid

