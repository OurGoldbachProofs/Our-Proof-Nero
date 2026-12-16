import Q473Plus.Effect.BoundedCatalog

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport
variable {R : Type*} [Ring R] {k : ℕ}

def pairingCoordinates (p : R →+ R →+ ℤ) (b : Fin k → R) : R →+ (Fin k → ℤ) where
  toFun x i := p (b i) x
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

theorem pairing_inj (p : R →+ R →+ ℤ) (b : Fin k → R)
    (pos : ∀ x, p x x = 0 → x = 0)
    (full : ∀ x, ∃ n : ℤ, n ≠ 0 ∧ ∃ c : Fin k → ℤ, n • x = ∑ i, c i • b i) :
    Function.Injective (pairingCoordinates p b) := by
  intro x y h
  apply sub_eq_zero.mp
  apply pos
  obtain ⟨n,hn,c,hc⟩ := full (x-y)
  have zero (i : Fin k) : p (b i) (x-y) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrFun h i
  let ev : R →+ ℤ :=
    { toFun := fun z => p z (x-y)
      map_zero' := by simp
      map_add' := fun z w => by simp }
  have hz (i : Fin k) : ev (b i) = 0 := zero i
  have e := congrArg ev hc
  simp only [map_zsmul,map_sum,hz,smul_zero,Finset.sum_const_zero] at e
  exact (smul_eq_zero.mp e).resolve_left hn

theorem pairing_det (p : R →+ R →+ ℤ) (b : Fin k → R)
    (inj : Function.Injective (pairingCoordinates p b))
    (ind : ∀ c : Fin k → ℤ, (∑ i, c i • b i) = 0 → c = 0) :
    (Matrix.of fun i t => pairingCoordinates p b (b t) i).det ≠ 0 := by
  intro h
  obtain ⟨c,hc,ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hc
  apply ind
  apply inj
  rw [map_zero,map_sum]
  simp only [map_zsmul]
  refine Eq.trans ?_ ker
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply]
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,zsmul_eq_mul,Int.cast_id]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem short_catalog (p : R →+ R →+ ℤ) (b : Fin k → R)
    (pos : ∀ x, p x x = 0 → x = 0)
    (full : ∀ x, ∃ n : ℤ, n ≠ 0 ∧ ∃ c : Fin k → ℤ, n • x = ∑ i, c i • b i)
    (ind : ∀ c : Fin k → ℤ, (∑ i, c i • b i) = 0 → c = 0)
    (len : R → ℝ) (nonneg : ∀ x, 0 ≤ len x)
    (cs : ∀ x y, |(p x y : ℝ)| ≤ len x * len y)
    (submul : ∀ x y, len (x*y) ≤ len x * len y)
    (B : ℕ) (short : ∀ i, len (b i) ≤ B) :
    ∃ D : Coordinates (1 : R) k, regularCoefficients D ∈ computedCatalog (B^2) (B^3) k := by
  have inj := pairing_inj p b pos full
  refine computed_cover b _ inj _ _ (pairing_det p b inj ind) ?_ ?_
  · intro i t
    have h := (cs (b i) (b t)).trans
      (mul_le_mul (short i) (short t) (nonneg _) (Nat.cast_nonneg _))
    rw [← sq] at h
    change |p (b i) (b t)| ≤ _
    exact_mod_cast h
  · intro q l t
    have h := (cs (b l) (b t * b q)).trans
      (mul_le_mul (short l) ((submul _ _).trans
        (mul_le_mul (short t) (short q) (nonneg _) (Nat.cast_nonneg _)))
        (nonneg _) (Nat.cast_nonneg _))
    rw [show (B : ℝ) * (B * B) = (B : ℝ)^3 by ring] at h
    change |p (b l) (b t * b q)| ≤ _
    exact_mod_cast h

end Q473Plus.Effect.RankTables

