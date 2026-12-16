import Q484.JointCrystal.ManyTests

namespace Q484.JointCrystal
open Q484.Crystal

theorem contractionBound {I : Type} [Fintype I] (a v : I → ℤ) (T : I → I → ℤ)
    {A B C : ℕ} (ha : ∀ i, |a i| ≤ (2 : ℤ)^A)
    (hv : ∀ i, |v i| ≤ (2 : ℤ)^B) (ht : ∀ i l, |T i l| ≤ (2 : ℤ)^C) :
    |∑ i, a i * (∑ l, T i l * v l)| ≤
      (Fintype.card I : ℤ)^2 * 2^(A+B+C) := by
  have inner (i : I) : |∑ l, T i l * v l| ≤
      (Fintype.card I : ℤ) * (2^C * 2^B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _l : I, (2 : ℤ)^C * 2^B := by
        apply Finset.sum_le_sum
        intro l _
        rw [abs_mul]
        exact mul_le_mul (ht i l) (hv l) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : I, (2 : ℤ)^A * ((Fintype.card I : ℤ) * (2^C * 2^B)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (ha i) (inner i) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_add, pow_add]
      ring

variable {ι κ : Type} [Fintype (Col ι κ)] {k : ℕ}

theorem finiteShearBits (ι κ : Type) [Fintype (Col ι κ)] (k : ℕ)
    (s : Finset (Fin 5 → ℤ)) :
    ∃ C : ℕ, ∀ b ∈ s, ∀ i l : Fin k → Col ι κ, |shearTensorInt b i l| ≤ (2 : ℤ)^C := by
  classical
  let size := fun b i l => (shearTensorInt (ι := ι) (κ := κ) (k := k) b i l).natAbs
  let C := s.sup (fun b => Finset.univ.sup (fun i => Finset.univ.sup (size b i)))
  refine ⟨C, ?_⟩
  intro b hb i l
  have h : size b i l ≤ C := by
    unfold C
    exact (Finset.le_sup (f := size b i) (Finset.mem_univ l)).trans
      ((Finset.le_sup (f := fun j => Finset.univ.sup (size b j)) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun t => Finset.univ.sup (fun j => Finset.univ.sup (size t j))) hb))
  have hh : (size b i l : ℤ) ≤ (2 : ℤ)^C := by
    exact_mod_cast h.trans (Nat.lt_two_pow_self (n := C)).le
  simpa [size] using hh

theorem manyTestsSmall {J D : Type} {S : Finset ℕ} {s : Finset (Fin 5 → ℤ)}
    (a : D → (Fin k → Col ι κ) → ℤ) (v : J → (Fin k → Col ι κ) → ℤ)
    {A B C r : ℕ} (ha : ∀ d i, |a d i| ≤ (2 : ℤ)^A)
    (hv : ∀ j i, |v j i| ≤ (2 : ℤ)^B)
    (ht : ∀ b ∈ s, ∀ i l : Fin k → Col ι κ, |shearTensorInt b i l| ≤ (2 : ℤ)^C)
    (hd : Fintype.card (Fin k → Col ι κ) ≤ 2^r)
    (hs : 2*r+A+B+C < S.card) :
    ∀ b ∈ s, ∀ d j, |∑ i, a d i * (∑ l, shearTensorInt b i l * v j l)| <
      (2 : ℤ)^S.card := by
  intro b hb d j
  have hh : (Fintype.card (Fin k → Col ι κ) : ℤ) ≤ (2 : ℤ)^r := by exact_mod_cast hd
  apply lt_of_le_of_lt (contractionBound _ _ _ (ha d) (hv j) (ht b hb))
  calc
    _ ≤ ((2 : ℤ)^r)^2 * 2^(A+B+C) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) (by positivity)
    _ = (2 : ℤ)^(2*r+A+B+C) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    _ < _ := pow_lt_pow_right₀ (by decide) hs

end Q484.JointCrystal
