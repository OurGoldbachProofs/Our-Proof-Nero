import Q473Plus.Lie.TraceSplit

namespace Q473Plus.Lie.Primes
open Q473.Rank

variable {N σ : Type} [Fintype N] [DecidableEq N] [Fintype σ] {r : ℕ}

/-- Reduction of an integral order, including the containment of a smaller
integral endomorphism module. The multiplication table need not be unique. -/
theorem reduced_order (L : Type) [Field L]
    (e : Fin r → Matrix N N ℤ) (A : σ → Matrix N N ℤ)
    (hunit : ∃ c : Fin r → ℤ, (1 : Matrix N N ℤ) = ∑ t, c t • e t)
    (hmul : ∀ i j, ∃ c : Fin r → ℤ, e i * e j = ∑ t, c t • e t)
    (hsub : ∀ s, ∃ c : Fin r → ℤ, A s = ∑ t, c t • e t) :
    ∃ E : Subalgebra L (Matrix N N L),
      (∀ t, (Int.castRingHom L).mapMatrix (e t) ∈ E) ∧
      (∀ a ∈ E, ∃ c : Fin r → L, a = ∑ t, c t • (Int.castRingHom L).mapMatrix (e t)) ∧
      (∀ y : σ → L, linComb A y ∈ E) := by
  let f : Matrix N N ℤ →+* Matrix N N L := (Int.castRingHom L).mapMatrix
  let V : Submodule L (Matrix N N L) :=
    { carrier := {a | ∃ c : Fin r → L, a = ∑ t, c t • f (e t)}
      zero_mem' := by exact ⟨fun _ => 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
        exact ⟨fun t => c t + d t, by simp [add_smul, Finset.sum_add_distrib]⟩
      smul_mem' := by
        rintro x _ ⟨c, rfl⟩
        exact ⟨fun t => x * c t, by simp [Finset.smul_sum, mul_smul]⟩ }
  have lift (a : Matrix N N ℤ) (h : ∃ c : Fin r → ℤ, a = ∑ t, c t • e t) : f a ∈ V := by
    obtain ⟨c, rfl⟩ := h
    refine ⟨fun t => (c t : L), ?_⟩
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  have hone : (1 : Matrix N N L) ∈ V := by simpa using lift 1 hunit
  have hprod : ∀ a ∈ V, ∀ b ∈ V, a * b ∈ V := by
    rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
    rw [Finset.sum_mul]
    apply V.sum_mem
    intro i _
    rw [Finset.mul_sum]
    apply V.sum_mem
    intro j _
    rw [smul_mul_assoc, mul_smul_comm, ← map_mul]
    exact V.smul_mem _ (V.smul_mem _ (lift _ (hmul i j)))
  let E : Subalgebra L (Matrix N N L) :=
    { carrier := V
      zero_mem' := V.zero_mem
      one_mem' := hone
      add_mem' := fun ha hb => V.add_mem ha hb
      mul_mem' := fun ha hb => hprod _ ha _ hb
      algebraMap_mem' := fun x => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact V.smul_mem x hone }
  refine ⟨E, ?_, fun _ ha => ha, ?_⟩
  · intro i
    exact lift _ ⟨fun t => if i = t then 1 else 0, by simp⟩
  · intro y
    have heq : linComb A y = ∑ s, y s • f (A s) := by
      ext i j
      simp only [linComb_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rfl
    rw [heq]
    exact V.sum_mem fun s _ => V.smul_mem _ (lift _ (hsub s))

end Q473Plus.Lie.Primes
