import Q484.Crystal.Generic

namespace Q484.Crystal
open MvPolynomial
noncomputable section

variable {ι K : Type*} [Field K] [CharZero K]
private abbrev Full (ι : Type*) := ι ⊕ (Fin 2 × Fin 2)
private abbrev Free (ι : Type*) := ι ⊕ Fin 3
private abbrev Mat := Matrix (Fin 2) (Fin 2) K

private def proj (b : Bool) : Free ι → Full ι :=
  Sum.elim Sum.inl (fun i => Sum.inr
    ((if b then ![(0,0),(0,1),(1,0)] else ![(0,1),(0,0),(1,1)]) i))

private def coords (b : Bool) (m : ι → K) (B : Mat (K := K)) :=
  markedEntries m B ∘ proj b

private theorem free_indep (b : Bool) (m : ι → K) (B : Mat (K := K))
    (sample : ∀ p : MvPolynomial (Full ι) ℚ, aeval (markedEntries m B) p = 0 →
      ∀ (n : ι → K) (z : Fin 5 → K), aeval (markedEntries n (fiveShears z)) p = 0) :
    AlgebraicIndependent ℚ (coords b m B) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  have ev (n : ι → K) (T : Mat (K := K)) :
      aeval (markedEntries n T) (rename (proj b) p) = aeval (coords b n T) p := by
    simp [aeval_rename, coords]
  have hh := sample _ ((ev m B).trans hp)
  suffices h : X (Sum.inr (0 : Fin 3) : Free ι) * p = 0 by
    exact (mul_eq_zero.mp h).resolve_left (X_ne_zero _)
  apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_X, map_zero, map_mul, eval_X, map_zero, eval_map]
  by_cases hx : x (.inr 0) = 0
  · rw [hx, zero_mul]
  let a := x (.inr 0)
  let c := x (.inr 1)
  let d := x (.inr 2)
  let T : Mat (K := K) := if b then !![a,c;d,(1+c*d)/a] else !![c,a;(c*d-1)/a,d]
  have ha : a ≠ 0 := hx
  have ht : T.det = 1 := by
    cases b <;> simp [T, Matrix.det_fin_two, mul_div_cancel₀ _ ha] <;> ring
  obtain ⟨z, hz⟩ := fiveShears_surj _ ht
  have he := hh (fun i => x (.inl i)) z
  rw [hz, ev] at he
  have hc : coords b (fun i => x (.inl i)) T = x := by
    funext i
    rcases i with i | j
    · rfl
    · cases b <;> fin_cases j <;> rfl
  rw [hc] at he
  change _ * aeval x p = 0
  rw [he, mul_zero]

variable (F : Type*) [Field F] [CharZero F] [Algebra F K]

private theorem chart_clear (b : Bool) (p : MvPolynomial (Full ι) F) :
    ∃ (q : MvPolynomial (Free ι) F) (k : ℕ), ∀ (n : ι → K) (T : Mat (K := K)),
      T.det = 1 → aeval (coords b n T) q =
        aeval (markedEntries n T) p * (coords b n T (.inr 0)) ^ k := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨C r, 0, by simp⟩
  | add p r hp hr =>
    obtain ⟨q,k,hq⟩ := hp
    obtain ⟨s,l,hs⟩ := hr
    refine ⟨q * X (.inr 0) ^ l + s * X (.inr 0) ^ k, k+l, fun n T ht => ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_X, hq n T ht, hs n T ht, pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨q,k,hq⟩ := hp
    have aux : ∃ u : MvPolynomial (Free ι) F, ∀ (n : ι → K) (T : Mat (K := K)),
        T.det = 1 → aeval (coords b n T) u =
          markedEntries n T i * coords b n T (.inr 0) := by
      rcases i with i | ⟨i,j⟩
      · refine ⟨X (.inl i) * X (.inr 0), fun n T _ => ?_⟩
        rw [map_mul, aeval_X, aeval_X]
        rfl
      let a : MvPolynomial (Free ι) F := X (.inr 0)
      let c : MvPolynomial (Free ι) F := X (.inr 1)
      let d : MvPolynomial (Free ι) F := X (.inr 2)
      refine ⟨(if b then !![a*a,c*a;d*a,1+c*d] else !![c*a,a*a;c*d-1,d*a]) i j,
        fun n T ht => ?_⟩
      rw [Matrix.det_fin_two] at ht
      cases b <;> fin_cases i <;> fin_cases j <;>
        simp [a,c,d,coords,proj,markedEntries] <;>
        first | linear_combination ht | linear_combination -ht
    obtain ⟨u, hu⟩ := aux
    refine ⟨q*u, k+1, fun n T ht => ?_⟩
    rw [map_mul, hq n T ht, hu n T ht, map_mul, aeval_X, pow_succ]
    ring

theorem rationalSample_extend [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (m : ι → K) (B : Matrix (Fin 2) (Fin 2) K) (hB : B.det = 1)
    (sample : ∀ p : MvPolynomial (Full ι) ℚ, aeval (markedEntries m B) p = 0 →
      ∀ (n : ι → K) (z : Fin 5 → K), aeval (markedEntries n (fiveShears z)) p = 0)
    (p : MvPolynomial (Full ι) F) (hp : aeval (markedEntries m B) p = 0)
    (n : ι → K) (z : Fin 5 → K) : aeval (markedEntries n (fiveShears z)) p = 0 := by
  have hT := fiveShears_det z
  obtain ⟨b,hb⟩ : ∃ b : Bool, coords b n (fiveShears z) (.inr 0) ≠ 0 := by
    by_cases h : fiveShears z 0 0 = 0
    · refine ⟨false, ?_⟩
      change fiveShears z 0 1 ≠ 0
      intro e
      simp [Matrix.det_fin_two, h, e] at hT
    exact ⟨true,h⟩
  obtain ⟨q,k,hq⟩ := chart_clear (K := K) F b p
  have hi : AlgebraicIndependent F (coords b m B) :=
    (free_indep b m B sample).extendScalars F
  have hz : q = 0 := algebraicIndependent_iff.mp hi q (by rw [hq m B hB, hp, zero_mul])
  have he := hq n _ hT
  rw [hz,map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ hb)

end
end Q484.Crystal
