import Mathlib

namespace Q484.Signed
noncomputable section
open Polynomial

variable (K : Type*) [Field K] {ι : Type*} (e : ι → ℕ)

/-- The finite direct sum of the quotients K[X]/(X^(e i)), in product coordinates. -/
abbrev localFactors := ∀ i, AdjoinRoot ((X : K[X]) ^ e i)

def localFactorPowerBasis (n : ℕ) :
    Module.Basis (Fin n) K (AdjoinRoot ((X : K[X]) ^ n)) :=
  (AdjoinRoot.powerBasis (pow_ne_zero n (X_ne_zero (R := K)))).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim _).trans (natDegree_X_pow n)))

theorem localFactorPowerBasis_apply (n : ℕ) (j : Fin n) :
    localFactorPowerBasis K n j = AdjoinRoot.root ((X : K[X]) ^ n) ^ j.val := by
  rw [localFactorPowerBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis_gen]
  rfl

def localFactorX : Module.End K (localFactors K e) where
  toFun v i := AdjoinRoot.root ((X : K[X]) ^ e i) * v i
  map_add' v w := by funext i; simp [mul_add]
  map_smul' a v := by funext i; simp [mul_smul_comm]

theorem localFactorX_pow (n : ℕ) (v : localFactors K e) (i : ι) :
    (localFactorX K e ^ n) v i = AdjoinRoot.root ((X : K[X]) ^ e i) ^ n * v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
    change AdjoinRoot.root ((X : K[X]) ^ e i) * ((localFactorX K e ^ n) v i) = _
    rw [ih]

theorem localFactor_root_pow (n : ℕ) :
    AdjoinRoot.root ((X : K[X]) ^ n) ^ n = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

variable [fi : Fintype ι]

include fi in
theorem localFactorX_nilpotent : IsNilpotent (localFactorX K e) := by
  refine ⟨∑ i, e i, ?_⟩
  apply LinearMap.ext
  intro v
  funext i
  have hi : e i ≤ ∑ j, e j :=
    Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [localFactorX_pow, pow_eq_zero_of_le hi (localFactor_root_pow K (e i)), zero_mul]
  rfl

def localFactorBasis : Module.Basis (Σ i, Fin (e i)) K (localFactors K e) :=
  Pi.basis (fun i => localFactorPowerBasis K (e i))

theorem localFactors_finrank : Module.finrank K (localFactors K e) = ∑ i, e i := by
  rw [Module.finrank_eq_card_basis (localFactorBasis K e), Fintype.card_sigma]
  simp

variable [dec : DecidableEq ι]

theorem localFactorBasis_apply (i : ι) (j : Fin (e i)) :
    localFactorBasis K e ⟨i,j⟩ =
      Pi.single i (AdjoinRoot.root ((X : K[X]) ^ e i) ^ j.val) := by
  rw [localFactorBasis, Pi.basis_apply, localFactorPowerBasis_apply]

include dec in
theorem localFactorX_basis (i : ι) (j : Fin (e i)) (hj : j.val + 1 < e i) :
    localFactorX K e (localFactorBasis K e ⟨i,j⟩) =
      localFactorBasis K e ⟨i,⟨j.val + 1, hj⟩⟩ := by
  rw [localFactorBasis_apply, localFactorBasis_apply]
  funext k
  by_cases hk : k = i
  · subst k
    simp [localFactorX, pow_succ']
  · simp [localFactorX, Pi.single_eq_of_ne hk]

include dec in
theorem localFactorX_last (i : ι) (j : Fin (e i)) (hj : j.val + 1 = e i) :
    localFactorX K e (localFactorBasis K e ⟨i,j⟩) = 0 := by
  rw [localFactorBasis_apply]
  funext k
  by_cases hk : k = i
  · subst k
    simp only [localFactorX, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
      Pi.zero_apply, ← pow_succ', hj, localFactor_root_pow]
  · simp [localFactorX, Pi.single_eq_of_ne hk]

end
end Q484.Signed
