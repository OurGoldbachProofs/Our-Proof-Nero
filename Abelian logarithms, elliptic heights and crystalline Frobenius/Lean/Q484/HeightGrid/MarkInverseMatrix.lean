import Q484.HeightGrid.MarkInverseSmall
import Q484.HeightGrid.MarkInverseAnalytic

namespace Q484.HeightGrid
open MvPolynomial NumberField Q484.Crystal
variable {I J F K S T : Type} [Field F] [NumberField F] [NormedField K]
variable {L base N u v u' v' : ℕ}
variable [CompleteSpace K] [IsUltrametricDist K]

theorem MatrixExpansion.xiInverse
    (i : S → T → I) (ξ : S → T → MarkIndex I J) (a : S → T → Fin (L+1) → F)
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (B : ℝ)
    (hx : ∀ s t j, ∃ z : 𝓞 F,
      ((base^(j.val+u) * j.val.factorial * N^(j.val+v) : ℕ) : F) * a s t j = algebraMap (𝓞 F) F z)
    (hc : ∀ s t, ∃ z : 𝓞 F, ((base^u' * N^v' : ℕ) : F) * c (i s t) = algebraMap (𝓞 F) F z)
    (hu : u+u' ≤ 1) (hv : v+v' ≤ 1) (factor cut : ℕ) (hf : 1 ≤ factor)
    (hR : ∀ j, 0 ≤ R j)
    (hξ : ∀ s t, ‖x (.inl (ξ s t))‖ ≤ R (.inl (ξ s t)) * (1/2))
    (ha : ∀ s t j, ‖σ (a s t j)‖ * (R (.inr (i s t)) * R (.inl (ξ s t))^j.val) ≤ 1)
    (hne : ∀ s t, σ (c (i s t)) ≠ 0)
    (hsmall : ∀ s t, ‖σ (c (i s t))‖ ≤ R (.inr (i s t)) * (1/2))
    (hB : ∀ s t, R (.inr (i s t)) ≤ B) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut 0 0 B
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
    exact xiSmall_integral _ _ _ _ (hx s t) (hc s t) hu hv factor cut hf
      ⟨X (.inl (ξ s t)), by simp [smallCoordinate]⟩

end Q484.HeightGrid
