import Mathlib
namespace Gaps.Fac
def liftBoundary {K : ℕ} (b : Fin (K-1)) : Fin K := ⟨b.val, by omega⟩

theorem exponents {K : ℕ} (level : Fin (K-1) → ℕ) (σ : Equiv.Perm (Fin (K-1))) :
    ∃ e : Fin K → ℕ, Function.Injective e ∧ ∀ b c : Fin (K-1),
      e (liftBoundary b) < e (liftBoundary c) ↔
        level c < level b ∨ (level b = level c ∧ σ b < σ c) := by
  let D := Finset.univ.sup level
  have bd (b : Fin (K-1)) : level b ≤ D := Finset.le_sup (f := level) (Finset.mem_univ b)
  let f (b : Fin (K-1)) := (D - level b) * (K+1) + (σ b).val + 1
  have step (b c : Fin (K-1)) (h : level c < level b) : f b < f c := by
    have d := bd b
    have l := Nat.mul_le_mul_right (K+1) (show D - level b + 1 ≤ D - level c by omega)
    rw [Nat.add_mul, one_mul] at l
    unfold f
    omega
  have cmp (b c : Fin (K-1)) : f b < f c ↔
      level c < level b ∨ (level b = level c ∧ σ b < σ c) := by
    rcases lt_trichotomy (level c) (level b) with h|h|h
    · exact iff_of_true (step b c h) (.inl h)
    · unfold f; rw [h]; omega
    · exact iff_of_false (not_lt_of_gt (step c b h)) (by omega)
  have inj : Function.Injective f := by
    intro b c eq
    have u := mt (cmp b c).mpr (not_lt_of_ge eq.ge)
    have v := mt (cmp c b).mpr (not_lt_of_ge eq.le)
    apply σ.injective
    omega
  let e (i : Fin K) := if h : i.val < K-1 then f ⟨i.val,h⟩ else 0
  refine ⟨e,?_,?_⟩
  · intro i j h
    unfold e at h
    split at h <;> split at h
    · apply Fin.ext; exact congrArg (fun x : Fin (K-1) => x.val) (inj h)
    · unfold f at h; omega
    · unfold f at h; omega
    · omega
  · intro b c
    simpa [e,liftBoundary,b.isLt,c.isLt] using cmp b c

theorem parameters (k : ℕ) (hk : 216 ≤ k) :
    ∃ M L : ℕ, k ≤ M ∧ M ≤ 2*k ∧ 216 ∣ M ∧
      192*(k:ℝ) ≤ Real.log ((M*2^L:ℕ):ℝ) ∧ Real.log ((M*2^L:ℕ):ℝ) ≤ 192*k+1 := by
  let M := 216*(k/216+1)
  have hm : k ≤ M := by unfold M; omega
  have hu : M ≤ 2*k := by unfold M; omega
  have hp : 0 < M := by omega
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have x : 0 ≤ (192*(k:ℝ)-Real.log M)/Real.log 2 := by
    apply div_nonneg _ h2.le
    have hu' : (M:ℝ) ≤ 2*k := by exact_mod_cast hu
    linarith [Real.log_le_sub_one_of_pos (show 0 < (M:ℝ) by positivity), Nat.cast_nonneg (α := ℝ) k]
  let L := ⌈(192*(k:ℝ)-Real.log M)/Real.log 2⌉₊
  refine ⟨M,L,hm,hu,dvd_mul_right _ _,?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have lo : 192*(k:ℝ)-Real.log M ≤ (L:ℝ)*Real.log 2 :=
    (div_le_iff₀ h2).mp (Nat.le_ceil _)
  have hi : (L:ℝ)-1 < (192*(k:ℝ)-Real.log M)/Real.log 2 := by
    unfold L
    linarith [Nat.ceil_lt_add_one x]
  constructor
  · linarith
  · linarith [(lt_div_iff₀ h2).mp hi, Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
#print axioms exponents
#print axioms parameters
end Gaps.Fac
