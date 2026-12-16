import Q484.Signed.CMMarkTaylor
import Q484.Signed.CMMarkFactorial

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial NumberField Q484.Crystal
variable {I J F K : Type} [Field F] [NumberField F] [NormedField K] [IsUltrametricDist K]
variable {base N factor cut c : ℕ}

theorem cm_mark_factorial_series_fin (ξ : MarkIndex I J)
    (b : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (P : PowerSeries F) (L : ℕ)
    (hP : CMFactorial base c P) (hf : c ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (ha : ∀ i : Fin (L+1), ‖σ (PowerSeries.coeff i.val P)‖ * R (.inl ξ)^i.val ≤ 1) :
    MatrixExpansion b ((eval x).comp (MvPolynomial.map σ)) R base N factor cut 0 0 1
      (Matrix.of fun (_ _ : Unit) => ∑ i : Fin (L+1),
        σ (PowerSeries.coeff i.val P) * x (.inl ξ) ^ i.val) := by
  let a : Fin (L+1) → F := fun i => PowerSeries.coeff i.val P
  change ∀ i : Fin (L+1), ‖σ (a i)‖ * R (.inl ξ)^i.val ≤ 1 at ha
  have hA := (mul_nonneg (norm_nonneg _) (pow_nonneg (hR _) _)).trans (ha 0)
  have hj (h : ℕ) (i : Fin (L+1)) (hi : i ∈ (cmTaylorSeries ξ a).terms h) :
      ‖((eval x).comp (MvPolynomial.map σ)) ((cmTaylorSeries ξ a).jet h i)‖ *
        ∏ l, R ((cmTaylorSeries ξ a).index h i l) ≤ 1 := by
    have hh : i.val = h := (Finset.mem_filter.mp hi).2
    subst h
    simpa [cmTaylorSeries] using ha i
  refine ⟨_, fun _ _ => cmTaylorSeries ξ a, ?_, ?_, fun _ _ => hj, ?_, ?_⟩
  · intro s t
    refine (hasSum_sum (s := Finset.univ) (fun (i : Fin (L+1)) _ =>
      hasSum_ite_eq i.val (σ (a i) * x (.inl ξ) ^ i.val))).congr_fun ?_
    intro h
    simp only [MarkSeries.layer, markedLayer, cmTaylorSeries, smallCoordinate,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_sum,
      RingHom.comp_apply, map_mul, map_pow, map_C, map_X, eval_X, eval_C]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val = h
    · simp [hi]
    · simp [hi, Ne.symm hi]
  · intro s t h
    unfold MarkSeries.layer
    refine markedLayer_gauss IsUltrametricDist.norm_add_le_max _ _ _ _ _ _ _ hA
      (by norm_num) (fun i l => R ((cmTaylorSeries ξ a).index h i l))
      (fun _ _ => hR _) (hj h) ?_
    intro i _ l
    simpa [cmTaylorSeries, smallCoordinate] using hξ
  · intro s t h _ i _
    simp [cmTaylorSeries]
  · intro s t h _ i hi
    have hh : i.val = h := (Finset.mem_filter.mp hi).2
    subst h

    let z : 𝓞 F := ⟨_, hP i.val⟩
    have hz : ((base^i.val * (c*i.val).factorial : ℕ) : F) * a i =
        algebraMap (𝓞 F) F z := by
      rw [Nat.cast_mul, Nat.cast_pow]
      rfl
    have hp : clearsGrid (base^i.val * (c*i.val).factorial)
        (C (a i) : MvPolynomial (MarkParam I J) F) :=
      ⟨C z, by rw [← map_mul, hz, map_C]⟩
    have hx : clearsGrid 1 (X (.inl ξ) : MvPolynomial (MarkParam I J) F) :=
      ⟨X (.inl ξ), by simp⟩
    have H := hp.mul (hx.pow i.val)
    simp only [one_pow, mul_one] at H
    by_cases hzero : i.val = 0
    · refine ⟨[], 0, i.val, 0, by simp, by simp, le_rfl, by omega, by omega, ?_⟩
      simpa [MarkSeries.term, cmTaylorSeries, smallCoordinate, hzero] using H
    · refine ⟨[i.val], 0, i.val, 0,
        by intro q hq; rw [List.mem_singleton.mp hq]; exact Nat.pos_of_ne_zero hzero,
        by simp, le_rfl, by omega, by omega, ?_⟩
      simp only [MarkSeries.term, cmTaylorSeries, smallCoordinate, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.length_cons, List.length_nil, Nat.factorial_zero, Nat.zero_add, Nat.factorial_one,
        pow_zero, mul_one]
      apply H.dvd
      exact mul_dvd_mul (dvd_refl _) (Nat.factorial_dvd_factorial (Nat.mul_le_mul_right i.val hf))

theorem cm_mark_factorial_series (ξ : MarkIndex I J)
    (b : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (P : PowerSeries F) (L : ℕ)
    (hP : CMFactorial base c P) (hf : c ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (ha : ∀ i : ℕ, ‖σ (PowerSeries.coeff i P)‖ * R (.inl ξ)^i ≤ 1) :
    MatrixExpansion b ((eval x).comp (MvPolynomial.map σ)) R base N factor cut 0 0 1
      (Matrix.of fun (_ _ : Unit) => ∑ i : Fin (L+1),
        σ (PowerSeries.coeff i.val P) * x (.inl ξ) ^ i.val) := by
  exact cm_mark_factorial_series_fin ξ b σ x R P L hP hf hR hξ (fun i => ha i.val)

end Q484.Signed

