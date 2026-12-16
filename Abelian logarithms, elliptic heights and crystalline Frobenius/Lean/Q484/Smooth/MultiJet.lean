import Mathlib

namespace Q484.Smooth
open Matrix Finset
noncomputable section

variable {d J : ℕ} {K : Type*} [Field K]

def jetDegree (a : Fin d → ℕ) := ∑ k, a k

abbrev JetIndex (d J : ℕ) := {a : Fin d → ℕ // jetDegree a < J}

instance jetIndexFinite : Fintype (JetIndex d J) := by
  classical
  let f : JetIndex d J → Fin d → Fin J := fun a k =>
    ⟨a.val k, lt_of_le_of_lt (Finset.single_le_sum
      (f := a.val) (fun _ _ => Nat.zero_le _) (mem_univ k)) a.property⟩
  apply Fintype.ofInjective f
  intro a b e
  exact Subtype.ext (funext fun k => congrArg Fin.val (congrFun e k))

def jetRaise (a : Fin d → ℕ) (k : Fin d) : Fin d → ℕ :=
  fun l => a l + if l = k then 1 else 0

theorem jetDegree_raise (a : Fin d → ℕ) (k : Fin d) :
    jetDegree (jetRaise a k) = jetDegree a + 1 := by
  simp [jetDegree, jetRaise, sum_add_distrib]

def jetPartial (K : Type*) [Field K] (J : ℕ) (k : Fin d) :
    Matrix (JetIndex d J) (JetIndex d J) K :=
  Matrix.of fun a b => if b.val = jetRaise a.val k then (b.val k : K) else 0

def jetCoeff (z : Fin d → K) (a : Fin d → ℕ) : K :=
  ∏ l, z l ^ a l / (a l).factorial

def multiJetColumn (J : ℕ) (z : Fin d → K) : JetIndex d J → K :=
  fun a => jetCoeff z a.val

variable [CharZero K]

theorem jetCoeff_raise (z : Fin d → K) (a : Fin d → ℕ) (k : Fin d) :
    (jetRaise a k k : K) * jetCoeff z (jetRaise a k) = z k * jetCoeff z a := by
  unfold jetCoeff
  rw [← Finset.mul_prod_erase _ _ (mem_univ k),
      ← Finset.mul_prod_erase _ (fun l => z l ^ a l / ((a l).factorial : K)) (mem_univ k),
      ← mul_assoc, ← mul_assoc]
  congr 1
  · simp only [jetRaise, ite_true, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hn : ((a k + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a k)
    field_simp
    <;> ring
  · apply Finset.prod_congr rfl
    intro l hl
    simp [jetRaise, (mem_erase.mp hl).1]

theorem jetPartial_column (z : Fin d → K) (k : Fin d) (a : JetIndex d J) :
    (jetPartial K J k *ᵥ multiJetColumn J z) a =
      if jetDegree a.val + 1 < J then z k * multiJetColumn J z a else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, jetPartial, Matrix.of_apply]
  split
  next h =>
    let b : JetIndex d J := ⟨jetRaise a.val k, by rwa [jetDegree_raise]⟩
    rw [Finset.sum_eq_single b]
    · rw [if_pos (show b.val = jetRaise a.val k from rfl)]
      exact jetCoeff_raise z a.val k
    · intro c _ hc
      have hn : c.val ≠ jetRaise a.val k := fun he => hc (Subtype.ext he)
      simp [hn]
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro b _
    have hn : b.val ≠ jetRaise a.val k := by
      intro he
      have hb := b.property
      rw [he, jetDegree_raise] at hb
      exact h hb
    simp [hn]

end
end Q484.Smooth
