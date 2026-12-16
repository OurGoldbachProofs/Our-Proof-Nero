import Mathlib

namespace Q484.Katz

theorem katz_roots {F K : Type*} [Field F] [Field K] [Algebra F K]
    {M : Matrix (Fin 2) (Fin 2) K} (a t d : F)
    (ht : algebraMap F K t = M.trace) (hd : algebraMap F K d = M.det)
    (root : (algebraMap F K a) ^ 2 - M.trace * algebraMap F K a + M.det = 0)
    (sep : M.trace ^ 2 ≠ 4 * M.det) :
    ∃ b : Fin 2 → F, b 0 = a ∧ b 0 ≠ b 1 ∧
      ∀ i, (algebraMap F K (b i)) ^ 2 - M.trace * algebraMap F K (b i) + M.det = 0 := by
  refine ⟨![a, t - a], rfl, ?_, ?_⟩
  · change a ≠ t - a
    intro h
    have he := congrArg (algebraMap F K) h
    rw [map_sub, ht] at he
    apply sep
    linear_combination -4 * root + (2 * algebraMap F K a - M.trace) * he
  · intro i
    fin_cases i
    · exact root
    · change (algebraMap F K (t - a)) ^ 2 - M.trace * algebraMap F K (t - a) + M.det = 0
      rw [map_sub, ht, ← hd]
      rw [← hd] at root
      linear_combination root

end Q484.Katz
