import Q484.Signed.LocalKummerTate

namespace Q484.Signed
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime]

private theorem kummerRaise {S : Type*} [AddCommGroup S] (d : ℕ → S)
    (hs : ∀ n, p • d (n+1) = d n) (n k : ℕ) :
    p ^ k • d (n+k) = d n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, Nat.add_succ, hs, ih]

private theorem kummerRaiseMul {S : Type*} [AddCommGroup S] (d : ℕ → S)
    (hs : ∀ n, p • d (n+1) = d n) (n k m : ℕ) :
    m • d n = (m * p ^ k) • d (n+k) := by
  rw [mul_smul, kummerRaise p d hs]

private theorem kummerCompatibleHom {S : Type*} [AddCommGroup S] (d : ℕ → S)
    (hz : d 0 = 0) (hs : ∀ n, p • d (n+1) = d n) :
    ∃ f : kummerPrimary p →+ S, ∀ n, f (kummerFraction p n) = d n := by
  have ht (n : ℕ) : p ^ n • d n = 0 := by
    simpa only [zero_add, hz] using kummerRaise p d hs 0 n
  have well (n m k l : ℕ)
      (h : m • kummerFraction p n = l • kummerFraction p k) : m • d n = l • d k := by
    rw [kummerRaiseMul p (kummerFraction p) (kummerFraction_succ p) n k m,
      kummerRaiseMul p (kummerFraction p) (kummerFraction_succ p) k n l,
      Nat.add_comm k n, nsmul_eq_nsmul_iff_modEq, kummerFraction_order] at h
    rw [kummerRaiseMul p d hs n k m, kummerRaiseMul p d hs k n l,
      Nat.add_comm k n, nsmul_eq_nsmul_iff_modEq]
    exact Nat.ModEq.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (ht (n+k))) h
  choose level num repr using kummerFraction_surj p
  let f : kummerPrimary p → S := fun x => num x • d (level x)
  have spec (n m : ℕ) : f (m • kummerFraction p n) = m • d n :=
    well _ _ _ _ (repr (m • kummerFraction p n)).symm
  have hf : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    obtain ⟨n, m, rfl⟩ := kummerFraction_surj p x
    obtain ⟨k, l, rfl⟩ := kummerFraction_surj p y
    rw [kummerRaiseMul p (kummerFraction p) (kummerFraction_succ p) n k m,
      kummerRaiseMul p (kummerFraction p) (kummerFraction_succ p) k n l,
      Nat.add_comm k n, ← add_smul, spec, spec, spec, add_smul]
  refine ⟨{ toFun := f, map_zero' := by simpa using spec 0 0
            map_add' := hf }, ?_⟩
  intro n
  change f (kummerFraction p n) = d n
  simpa using spec n 1

/-- A compatible family of Kummer maps determines a map on the full tensor product. -/
theorem kummerCompatible {P S : Type*} [AddCommGroup P] [AddCommGroup S]
    (d : ℕ → P →+ S) (hz : ∀ x, d 0 x = 0) (hs : ∀ n x, p • d (n+1) x = d n x) :
    ∃ f : (P ⊗[ℤ] kummerPrimary p) →+ S,
      ∀ x n, f (x ⊗ₜ[ℤ] kummerFraction p n) = d n x := by
  obtain ⟨g, hg⟩ := kummerCompatibleHom p d (AddMonoidHom.ext hz)
    (fun n => AddMonoidHom.ext (hs n))
  let b : P →+ (kummerPrimary p →ₗ[ℤ] S) :=
    { toFun := fun x => (show kummerPrimary p →+ S from
        { toFun := fun t => g t x
          map_zero' := by simp
          map_add' := by intro t u; simp }).toIntLinearMap
      map_zero' := by ext t; simp
      map_add' := by intro x y; ext t; simp }
  refine ⟨(TensorProduct.lift b.toIntLinearMap).toAddMonoidHom, ?_⟩
  intro x n
  change g (kummerFraction p n) x = d n x
  rw [hg]

end Q484.Signed
