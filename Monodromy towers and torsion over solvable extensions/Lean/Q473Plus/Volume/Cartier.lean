import Mathlib

namespace Q473Plus.Volume.Cartier

variable {A R : Type} [AddCommGroup A] [Module ℂ A]
    [CommRing R] [Algebra ℂ R] (chart : A →ₗ[ℂ] R) (x : R)

/-- Vanishing to order j in a trivialization where x cuts out the
boundary. The equation x need not be reduced. -/
def vanishing (j : ℕ) : Submodule ℂ A where
  carrier := {s | x ^ j ∣ chart s}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change x ^ j ∣ chart (a + b)
    rw [map_add]
    exact dvd_add ha hb
  smul_mem' := by
    intro c a ha
    change x ^ j ∣ chart (c • a)
    rw [map_smul, Algebra.smul_def]
    exact dvd_mul_of_dvd_right ha _

theorem zero_stage : vanishing chart x 0 = ⊤ := by
  ext s
  change (x ^ 0 ∣ chart s) ↔ _
  simp

variable [IsDomain R] (hx : x ≠ 0)

/-- Division is linear on the exact domain of divisibility. -/
noncomputable def divide (j : ℕ) : vanishing chart x j →ₗ[ℂ] R where
  toFun s := Classical.choose (show x ^ j ∣ chart s.val from s.property)
  map_add' := by
    intro s t
    apply mul_left_cancel₀ (pow_ne_zero j hx)
    rw [mul_add]
    rw [← Classical.choose_spec (show x ^ j ∣ chart (s+t).val from (s+t).property),
      ← Classical.choose_spec (show x ^ j ∣ chart s.val from s.property),
      ← Classical.choose_spec (show x ^ j ∣ chart t.val from t.property)]
    exact map_add chart s.val t.val
  map_smul' := by
    intro c s
    apply mul_left_cancel₀ (pow_ne_zero j hx)
    rw [mul_smul_comm]
    rw [← Classical.choose_spec (show x ^ j ∣ chart (c • s).val from (c • s).property),
      ← Classical.choose_spec (show x ^ j ∣ chart s.val from s.property)]
    exact map_smul chart c s.val

theorem divide_spec (j : ℕ) (s : vanishing chart x j) :
    chart s.val = x ^ j * divide chart x hx j s :=
  Classical.choose_spec (show x ^ j ∣ chart s.val from s.property)

/-- Local restriction of a section of L(-jB) to the full scheme B. -/
noncomputable def restrict (j : ℕ) :
    vanishing chart x j →ₗ[ℂ] (R ⧸ Ideal.span ({x} : Set R)) :=
  (Ideal.Quotient.mkₐ ℂ (Ideal.span ({x} : Set R))).toLinearMap.comp
    (divide chart x hx j)

theorem restrict_zero_iff (j : ℕ) (s : vanishing chart x j) :
    restrict chart x hx j s = 0 ↔ s.val ∈ vanishing chart x (j+1) := by
  change Ideal.Quotient.mk (Ideal.span ({x} : Set R)) (divide chart x hx j s) = 0 ↔
    x ^ (j+1) ∣ chart s.val
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, divide_spec chart x hx j s,
    pow_succ, mul_dvd_mul_iff_left (pow_ne_zero j hx)]

end Q473Plus.Volume.Cartier
