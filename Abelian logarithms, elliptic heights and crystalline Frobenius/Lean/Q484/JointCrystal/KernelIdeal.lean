import Q484.JointCrystal.Kernel

namespace Q484.JointCrystal
open Q484.Crystal
open MvPolynomial
noncomputable section

variable {ι K F : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
private abbrev Full (ι : Type) := ι ⊕ (Fin 2 × Fin 2)
private abbrev Free (ι : Type) := ι ⊕ Fin 3
private abbrev Mat {K : Type} := Matrix (Fin 2) (Fin 2) K

private def proj (b : Bool) : Free ι → Full ι :=
  Sum.elim Sum.inl (fun i => Sum.inr
    ((if b then ![(0,0),(0,1),(1,0)] else ![(0,1),(0,0),(1,1)]) i))

private def coords {K : Type} (b : Bool) (m : ι → K) (B : Mat (K := K)) :=
  markedEntries m B ∘ proj b

private theorem free_indep (b : Bool) (m : ι → K) (B : Mat (K := K))
    (sample : ∀ p : MvPolynomial (Full ι) F, aeval (markedEntries m B) p = 0 →
      ∀ (n : ι → K) (z : Fin 5 → K), aeval (markedEntries n (fiveShears z)) p = 0) :
    AlgebraicIndependent F (coords b m B) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  have ev (n : ι → K) (T : Mat (K := K)) :
      aeval (markedEntries n T) (rename (proj b) p) = aeval (coords b n T) p := by
    simp [aeval_rename, coords]
  have hh := sample _ ((ev m B).trans hp)
  suffices h : X (Sum.inr (0 : Fin 3) : Free ι) * p = 0 by
    exact (mul_eq_zero.mp h).resolve_left (X_ne_zero _)
  apply MvPolynomial.map_injective (algebraMap F K) (algebraMap F K).injective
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



private theorem chart_clear (b : Bool) (p : MvPolynomial (Full ι) F) :
    ∃ (q : MvPolynomial (Free ι) F) (k : ℕ), ∀ (R : Type) [CommRing R] [Algebra F R] (n : ι → R) (T : Mat (K := R)),
      T.det = 1 → aeval (coords b n T) q =
        aeval (markedEntries n T) p * (coords b n T (.inr 0)) ^ k := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨C r, 0, by intros; simp⟩
  | add p r hp hr =>
    obtain ⟨q,k,hq⟩ := hp
    obtain ⟨s,l,hs⟩ := hr
    refine ⟨q * X (.inr 0) ^ l + s * X (.inr 0) ^ k, k+l, fun R _ _ n T ht => ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_X, hq R n T ht, hs R n T ht, pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨q,k,hq⟩ := hp
    have aux : ∃ u : MvPolynomial (Free ι) F, ∀ (R : Type) [CommRing R] [Algebra F R] (n : ι → R) (T : Mat (K := R)),
        T.det = 1 → aeval (coords b n T) u =
          markedEntries n T i * coords b n T (.inr 0) := by
      rcases i with i | ⟨i,j⟩
      · refine ⟨X (.inl i) * X (.inr 0), fun R _ _ n T _ => ?_⟩
        rw [map_mul, aeval_X, aeval_X]
        rfl
      let a : MvPolynomial (Free ι) F := X (.inr 0)
      let c : MvPolynomial (Free ι) F := X (.inr 1)
      let d : MvPolynomial (Free ι) F := X (.inr 2)
      refine ⟨(if b then !![a*a,c*a;d*a,1+c*d] else !![c*a,a*a;c*d-1,d*a]) i j,
        fun R _ _ n T ht => ?_⟩
      rw [Matrix.det_fin_two] at ht
      cases b <;> fin_cases i <;> fin_cases j <;>
        simp [a,c,d,coords,proj,markedEntries] <;>
        first | linear_combination ht | linear_combination -ht
    obtain ⟨u, hu⟩ := aux
    refine ⟨q*u, k+1, fun R _ _ n T ht => ?_⟩
    rw [map_mul, hq R n T ht, hu R n T ht, map_mul, aeval_X, pow_succ]
    ring


private theorem cancel_cover {R : Type} [CommRing R] (x a b c d : R)
    (h : a*d-b*c = 1) (i j : ℕ) (hi : x*a^i = 0) (hj : x*b^j = 0) : x = 0 := by
  induction i generalizing x j with
  | zero => simpa using hi
  | succ i ih =>
    induction j generalizing x with
    | zero => simpa using hj
    | succ j jh =>
      have ha : x*a = 0 := ih (x*a) (j+1) (by rw [pow_succ] at hi; simpa [mul_assoc,mul_comm,mul_left_comm] using hi)
        (by simpa [mul_assoc,mul_comm,mul_left_comm] using congrArg (fun y => y*a) hj)
      have hb : x*b = 0 := jh (x*b)
        (by simpa [mul_assoc,mul_comm,mul_left_comm] using congrArg (fun y => y*b) hi)
        (by rw [pow_succ] at hj; simpa [mul_assoc,mul_comm,mul_left_comm] using hj)
      linear_combination d*ha-c*hb-x*h
def detRelation (ι F : Type) [Field F] : MvPolynomial (Full ι) F :=
  X (.inr (0,0)) * X (.inr (1,1)) - X (.inr (0,1)) * X (.inr (1,0)) - 1

theorem kernel_principal [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    {m : ι → K} {B : Matrix (Fin 2) (Fin 2) K}
    (hB : B.det = 1) (test : integerTests m B)
    (p : MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) F) :
    aeval (markedEntries m B) p = 0 ↔ detRelation ι F ∣ p := by
  have rel : aeval (markedEntries m B) (detRelation ι F) = 0 := by
    rw [Matrix.det_fin_two] at hB
    simp [detRelation, markedEntries, hB]
  refine ⟨fun hp => ?_, ?_⟩
  · let I := Ideal.span ({detRelation ι F} : Set (MvPolynomial (Full ι) F))
    let R := MvPolynomial (Full ι) F ⧸ I
    let f : MvPolynomial (Full ι) F →ₐ[F] R := Ideal.Quotient.mkₐ F I
    let n := fun i : ι => f (X (.inl i))
    let T : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j => f (X (.inr (i,j)))
    have ht : T.det = 1 := by
      have hh : f (detRelation ι F) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      simp only [detRelation,map_mul,map_sub,map_one] at hh
      rw [Matrix.det_fin_two]
      exact sub_eq_zero.mp hh
    have ef : (aeval (markedEntries n T) : MvPolynomial (Full ι) F →ₐ[F] R) = f := by
      ext i
      rw [aeval_X]
      cases i <;> rfl
    have kill (b : Bool) : ∃ k : ℕ, f p * coords b n T (.inr 0) ^ k = 0 := by
      obtain ⟨q,k,hq⟩ := chart_clear b p
      have hi : AlgebraicIndependent F (coords b m B) :=
        free_indep b m B (fun r hr u z => (kernel_iff hB test r).mp hr u _ (fiveShears_det z))
      have hz : q = 0 := algebraicIndependent_iff.mp hi q (by rw [hq K m B hB, hp, zero_mul])
      refine ⟨k, ?_⟩
      rw [← ef, ← hq R n T ht, hz, map_zero]
    obtain ⟨i,hi⟩ := kill true
    obtain ⟨j,hj⟩ := kill false
    rw [Matrix.det_fin_two] at ht
    have zero : f p = 0 := cancel_cover (f p) _ _ _ _ ht i j hi hj
    have mem : p ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp zero
    exact Ideal.mem_span_singleton.mp mem
  · rintro ⟨q,rfl⟩
    rw [map_mul,rel,zero_mul]

end
end Q484.JointCrystal

