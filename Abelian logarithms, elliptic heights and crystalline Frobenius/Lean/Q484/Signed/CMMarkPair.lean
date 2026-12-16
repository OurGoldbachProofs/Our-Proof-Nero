import Q484.Signed.CMMarkTaylor

namespace Q484.HeightGrid
open MvPolynomial NumberField Q484.Crystal
noncomputable section
variable {I J F K : Type} [Field F] [NumberField F] [NormedField K] [IsUltrametricDist K]
variable {base N factor cut k : ℕ}

def cmPairSeries (ξ η : MarkIndex I J) (i j : ℕ) (a : F) :
    MarkSeries I J F Unit where
  terms h := if h = i+j then Finset.univ else ∅
  jet _ _ := C a
  index _ _ l := if l.val < i then .inl ξ else .inl η

theorem cmPair_prod {M : Type} [CommMonoid M] (ξ η : MarkIndex I J) (i j : ℕ) (a : F)
    (v : MarkParam I J → M) :
    (∏ l, v ((cmPairSeries ξ η i j a).index (i+j) () l)) =
      v (.inl ξ)^i * v (.inl η)^j := by
  rw [Fin.prod_univ_add]
  apply congrArg₂ (· * ·)
  · simp [cmPairSeries, show ∀ l : Fin i, l.val < i from fun l => l.isLt]
  · simp [cmPairSeries, show ∀ l : ℕ, ¬ i+l < i by intro l; omega]

theorem MatrixExpansion.cmPair (ξ η : MarkIndex I J) (i j : ℕ) (a : F)
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (A : ℝ)
    (hint : ∃ z : 𝓞 F,
      ((base^(i+j+k) * (i+j).factorial * k.factorial * N^(i+j) : ℕ) : F) *
        a = algebraMap (𝓞 F) F z)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hη : ‖x (.inl η)‖ ≤ R (.inl η) * (1/2))
    (ha : ‖σ a‖ * R (.inl ξ)^i * R (.inl η)^j ≤ A) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut 0 k A
      (Matrix.of fun (_ _ : Unit) => σ a * (x (.inl ξ)^i * x (.inl η)^j)) := by
  let P := cmPairSeries ξ η i j a
  have hA : 0 ≤ A := (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (hR _) _))
    (pow_nonneg (hR _) _)).trans ha
  have hj (h : ℕ) (b : Unit) (hb : b ∈ P.terms h) :
      ‖((eval x).comp (MvPolynomial.map σ)) (P.jet h b)‖ *
        ∏ l, R (P.index h b l) ≤ A := by
    have hh : h = i+j := by
      by_contra he
      simp [P, cmPairSeries, he] at hb
    subst h
    cases b
    rw [cmPair_prod ξ η i j a R]
    simpa [P, cmPairSeries, mul_assoc] using ha
  refine ⟨_, fun _ _ => P, ?_, ?_, fun _ _ => hj, ?_, ?_⟩
  · intro s t
    refine (hasSum_ite_eq (i+j) (σ a * (x (.inl ξ)^i * x (.inl η)^j))).congr_fun ?_
    intro h
    by_cases hh : h = i+j
    · subst h
      have ht : P.terms (i+j) = {()} := by simp [P, cmPairSeries]
      simp only [MarkSeries.layer, markedLayer, ht, Finset.sum_singleton]
      rw [cmPair_prod ξ η i j a (smallCoordinate c)]
      simp [P, cmPairSeries, smallCoordinate]
    · simp [P, MarkSeries.layer, markedLayer, cmPairSeries, hh]
  · intro s t h
    unfold MarkSeries.layer
    refine markedLayer_gauss IsUltrametricDist.norm_add_le_max _ _ _ _ _ _ _ hA
      (by norm_num) (fun b l => R (P.index h b l)) (fun _ _ => hR _) (hj h) ?_
    intro b _ l
    by_cases he : l.val < i
    · simpa [P, cmPairSeries, he, smallCoordinate] using hξ
    · simpa [P, cmPairSeries, he, smallCoordinate] using hη
  · intro s t h _ b _
    simp [P, cmPairSeries]
  · intro s t h _ b hb
    have hh : h = i+j := by
      by_contra he
      simp [P, cmPairSeries, he] at hb
    subst h
    cases b
    obtain ⟨z,hz⟩ := hint
    have hp : clearsGrid (base^(i+j+k)*(i+j).factorial*k.factorial*N^(i+j))
        (C a : MvPolynomial (MarkParam I J) F) :=
      ⟨C z, by rw [← map_mul, hz, map_C]⟩
    have hx (u : MarkIndex I J) : clearsGrid 1 (X (.inl u) : MvPolynomial (MarkParam I J) F) :=
      ⟨X (.inl u), by simp⟩
    have H := hp.mul (((hx ξ).pow i).mul ((hx η).pow j))
    simp only [one_pow, mul_one] at H
    unfold MarkSeries.term
    rw [cmPair_prod ξ η i j a (smallCoordinate c)]
    by_cases hzero : i+j = 0
    · refine ⟨[], k, i+j+k, i+j, by simp, by simp, le_rfl, by omega, by omega, ?_⟩
      simpa [P, cmPairSeries, smallCoordinate, hzero] using H
    · refine ⟨[i+j], k, i+j+k, i+j, by intro q hq; rw [List.mem_singleton.mp hq]; exact Nat.pos_of_ne_zero hzero, by simp, le_rfl,
        by omega, by omega, ?_⟩
      simp only [P, cmPairSeries, smallCoordinate, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.length_cons, List.length_nil, mul_one]
      apply H.dvd
      obtain ⟨r,hr⟩ := Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_left (i+j) hf)
      refine ⟨r, ?_⟩
      rw [hr]
      ac_rfl

end
end Q484.HeightGrid
