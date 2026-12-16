import Q473Plus.Effect.Numerator
import Q473Plus.Effect.MatrixMatch
namespace Q473Plus.Effect.Coleman
open Q473.Polar Matrix
open scoped Matrix
variable {R : Type*} [NormedRing R] [NormedSpace ℚ R] [StarRing R] {P : ℕ}

theorem paired_scale (n : ℕ) (x y : Pairs R) :
    pairHerm (n • x) (n • y) = (n^2 : ℕ) • pairHerm x y := by
  simp only [pairHerm, Prod.smul_fst, Prod.smul_snd, ← Nat.cast_smul_eq_nsmul ℤ,
    herm_int_left, herm_int_right, Nat.cast_mul, pow_two, mul_smul, smul_add]

theorem integrality_pair (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L)
    (s : PolarPrime P) (z : L) (x y : Pairs R)
    (hx : x ∈ (L.toAddSubgroup.prod L.toAddSubgroup).prod (L.toAddSubgroup.prod L.toAddSubgroup))
    (hy : y ∈ (L.toAddSubgroup.prod L.toAddSubgroup).prod (L.toAddSubgroup.prod L.toAddSubgroup)) :
    pairHerm (polarT s.prime.ne_zero s.a s.c (skew z.val) x)
      (polarT s.prime.ne_zero s.a s.c (skew z.val) y) ∈ L := by
  obtain ⟨w,hw,he⟩ := numerator_divides L hs s z x y hx hy
  rw [← polarT_clear s.prime.ne_zero, ← polarT_clear s.prime.ne_zero, paired_scale,
    ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at he
  have hp : ((s.p^2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 s.prime.ne_zero
  rw [smul_right_injective R hp he]
  exact hw

theorem pullback_integral (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L)
    (s : PolarPrime P) (z : L) (i j : Fin 4) : pullbackMatrix z.val s i j ∈ L := by
  let b := fun k : Fin 4 => (Pi.single k (1:R) : Fin 4 → R)
  have hb (k : Fin 4) : pack.symm (b k) ∈
      (L.toAddSubgroup.prod L.toAddSubgroup).prod (L.toAddSubgroup.prod L.toAddSubgroup) := by
    apply (pack_mem _ _).mp
    rw [LinearEquiv.apply_symm_apply]
    intro a
    change (Pi.single k (1:R) : Fin 4 → R) a ∈ L
    by_cases ha : a = k
    · subst a
      simpa using L.one_mem
    · simpa [Pi.single_apply, ha] using L.zero_mem
  have h := integrality_pair L hs s z _ _ (hb i) (hb j)
  unfold pullbackMatrix
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.conjTranspose_apply, actionMatrix, Matrix.of_apply]
  rw [show ∀ a b c d : R, a + b + c + d = (a + b) + (c + d) from
    fun _ _ _ _ => add_assoc _ _ _]
  exact h

end Q473Plus.Effect.Coleman

