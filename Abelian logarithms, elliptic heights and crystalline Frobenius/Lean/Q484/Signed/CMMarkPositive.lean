import Q484.HeightGrid.MarkConstant

namespace Q484.HeightGrid
open MvPolynomial NumberField
open scoped Classical
noncomputable section
variable {I J F K X Y L : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Fintype X] [DecidableEq X]

def CMMarkPositive (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (R : MarkParam I J → ℝ) (base N factor cut deg jet n : ℕ) (B : ℝ)
    (M : Matrix X Y K) : Prop :=
  ∃ T : Type, ∃ P : X → Y → MarkSeries I J F T,
    (∀ i j, HasSum (fun h => φ ((P i j).layer c h)) (M i j)) ∧
    (∀ i j h, ‖φ ((P i j).layer c h)‖ ≤ B * (1/2 : ℝ)^h) ∧
    (∀ i j h, ∀ t ∈ (P i j).terms h,
      ‖φ ((P i j).jet h t)‖ * ∏ l, R ((P i j).index h t l) ≤ B) ∧
    (∀ i j h, h ≤ cut → ∀ t ∈ (P i j).terms h, ((P i j).jet h t).totalDegree ≤ deg) ∧
    (∀ i j, (P i j).layerIntegral c base N factor cut deg jet) ∧
    (∀ i j h, ∀ t ∈ (P i j).terms h, n ≤ h)

variable {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d e p q n m : ℕ} {A B : ℝ}

theorem CMMarkPositive.mul {Z : Type} {M : Matrix Z X K} {D : Matrix X Y K}
    (hp : CMMarkPositive c φ R base N factor cut d p n A M)
    (hq : CMMarkPositive c φ R base N factor cut e q m B D)
    (hR : ∀ i, 0 ≤ R i) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    CMMarkPositive c φ R base N factor cut (d+e) (p+q) (n+m) (A*B) (M*D) := by
  obtain ⟨T,P,hp,hP,hg,hd,hi,ho⟩ := hp
  obtain ⟨U,Q,hq,hQ,hg',hd',hi',ho'⟩ := hq
  refine ⟨_,MarkSeries.matrixMul P Q,
    MarkSeries.matrixMul_hasSum P Q c φ M D hp hq hP hQ,?_,
    MarkSeries.matrixMul_gauss P Q φ R hR hg hg',
    MarkSeries.matrixMul_degree P Q hd hd',
    MarkSeries.matrixMul_integral P Q hi hi',?_⟩
  intro i j h
  unfold MarkSeries.matrixMul
  rw [MarkSeries.sum_layer, map_sum]
  generalize (Finset.univ : Finset X) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, norm_zero]; positivity
  | @insert y s hy ih =>
    rw [Finset.sum_insert hy]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((MarkSeries.multiply_sum (P i y) (Q y j) c φ (hp i y) (hq y j)
        (hP i y) (hQ y j)).2 h) ih)


  intro i j h b hb
  rcases b with ⟨y,a,t,u⟩
  have hm := (Finset.mem_sigma.mp hb).2
  obtain ⟨ha,ht,hu⟩ := (show a ≤ h ∧ t ∈ (P i y).terms a ∧ u ∈ (Q y j).terms (h-a) by
    simpa [MarkSeries.multiply, Nat.lt_succ_iff] using hm)
  have hleft := ho i y a t ht
  have := ho' y j (h-a) u hu
  omega

theorem CMMarkPositive.forget {M : Matrix X Y K}
    (hp : CMMarkPositive c φ R base N factor cut d p n A M) :
    MatrixExpansion c φ R base N factor cut d p A M := by
  obtain ⟨T,P,hs,hn,hg,hd,hi,_⟩ := hp
  exact ⟨T,P,hs,hn,hg,hd,hi⟩

theorem MatrixExpansion.orderZero {M : Matrix X Y K}
    (hp : MatrixExpansion c φ R base N factor cut d p A M) :
    CMMarkPositive c φ R base N factor cut d p 0 A M := by
  obtain ⟨T,P,hs,hn,hg,hd,hi⟩ := hp
  exact ⟨T,P,hs,hn,hg,hd,hi,fun _ _ _ _ _ => Nat.zero_le _⟩

theorem CMMarkPositive.one [Nonempty (MarkParam I J)] :
    CMMarkPositive c φ R base N factor cut 0 0 0 1 (1 : Matrix X X K) := by
  let σ : F →+* K := φ.comp C
  have he : (1 : Matrix X X F).map σ = (1 : Matrix X X K) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [← he]
  apply MatrixExpansion.orderZero
  refine MatrixExpansion.constant c φ R σ (fun _ => rfl) _ (u := 0) (v := 0)
    le_rfl le_rfl zero_le_one ?_ ?_
  · intro i j
    refine ⟨(1 : Matrix X X (𝓞 F)) i j, ?_⟩
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · intro i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem CMMarkPositive.pow [Nonempty (MarkParam I J)] {M : Matrix X X K}
    (hp : CMMarkPositive c φ R base N factor cut d p 1 A M)
    (hR : ∀ i, 0 ≤ R i) (hA : 0 ≤ A) (k : ℕ) :
    CMMarkPositive c φ R base N factor cut (k*d) (k*p) k (A^k) (M^k) := by
  induction k with
  | zero => simpa using (CMMarkPositive.one (c := c) (φ := φ) (R := R)
      (base := base) (N := N) (factor := factor) (cut := cut) (X := X))
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul hp hR (pow_nonneg hA _) hA

end
end Q484.HeightGrid

