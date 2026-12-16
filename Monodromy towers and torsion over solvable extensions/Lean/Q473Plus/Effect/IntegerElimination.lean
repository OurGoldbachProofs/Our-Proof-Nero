import Mathlib

/-! Integer elimination with no division. The output lies in the integral
kernel and spans it over the rationals. Saturation is not needed for the
determinant search. -/
namespace Q473Plus.Effect.IntegerElimination

variable {M : Type*} [AddCommGroup M] {m : ℕ}

def combination (T : Fin m → M) (v : Fin m → ℤ) : M := ∑ i, v i • T i

def pivot (L : M →+ ℤ) (T : Fin m → M) (p : Fin m) (i : Fin m) : M :=
  L (T p) • T i - L (T i) • T p

def step (L : M →+ ℤ) (T : Fin m → M) : Fin m → M :=
  let s := Finset.univ.filter fun i => L (T i) ≠ 0
  if h : s.Nonempty then pivot L T (s.min' h) else T

def solve (T : Fin m → M) : List (M →+ ℤ) → Fin m → M
  | [] => T
  | L :: ls => step L (solve T ls)

theorem step_spec (L : M →+ ℤ) (T : Fin m → M) :
    (∀ i, L (step L T i) = 0) ∧ (∀ K : M →+ ℤ, (∀ i, K (T i) = 0) →
      ∀ i, K (step L T i) = 0) ∧
    (∀ v, L (combination T v) = 0 → ∃ a : ℤ, a ≠ 0 ∧
      combination (step L T) v = a • combination T v) := by
  unfold step
  dsimp only
  split
  next h =>
    let s := Finset.univ.filter fun i => L (T i) ≠ 0
    let p := s.min' h
    have hp : L (T p) ≠ 0 := (Finset.mem_filter.mp (s.min'_mem h)).2
    refine ⟨fun i => ?_, fun K hK i => ?_, fun v hv => ⟨L (T p), hp, ?_⟩⟩
    · simp [pivot, mul_comm]
    · simp [pivot, hK]
    · change (∑ i, v i • (L (T p) • T i - L (T i) • T p)) =
        L (T p) • ∑ i, v i • T i
      have hsum : ∑ i, v i * L (T i) = 0 := by
        simpa [combination] using hv
      simp only [smul_sub, Finset.sum_sub_distrib, ← mul_smul]
      rw [← Finset.sum_smul, hsum, zero_smul, sub_zero, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, mul_smul]
  next h =>
    refine ⟨fun i => ?_, fun _ hK => hK, fun v _ => ⟨1, one_ne_zero, (one_smul _ _).symm⟩⟩
    by_contra hn
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩

theorem sound (T : Fin m → M) (ls : List (M →+ ℤ)) (L : M →+ ℤ) (h : L ∈ ls) :
    ∀ i, L (solve T ls i) = 0 := by
  induction ls with
  | nil => simp at h
  | cons K tail ih =>
    rw [solve]
    rcases List.mem_cons.mp h with rfl | h
    · exact (step_spec _ _).1
    · exact (step_spec _ _).2.1 _ (ih h)

theorem complete (T : Fin m → M) (ls : List (M →+ ℤ)) (v : Fin m → ℤ)
    (h : ∀ L ∈ ls, L (combination T v) = 0) :
    ∃ a : ℤ, a ≠ 0 ∧ combination (solve T ls) v = a • combination T v := by
  induction ls with
  | nil => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | cons K tail ih =>
    obtain ⟨a, ha, he⟩ := ih (fun L hL => h L (List.mem_cons_of_mem _ hL))
    have hk : K (combination (solve T tail) v) = 0 := by
      rw [he, map_zsmul, h K List.mem_cons_self, smul_zero]
    obtain ⟨b, hb, hstep⟩ := (step_spec K (solve T tail)).2.2 v hk
    exact ⟨b * a, mul_ne_zero hb ha, by rw [solve, hstep, he, mul_smul]⟩

end Q473Plus.Effect.IntegerElimination
