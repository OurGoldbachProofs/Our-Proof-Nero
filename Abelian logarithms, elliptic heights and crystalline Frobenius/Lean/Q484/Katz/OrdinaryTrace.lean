import Mathlib

namespace Q484.Katz

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem add_small {u v : K} (hv : ‖v‖ < 1) :
    ‖u + v‖ = 1 ↔ ‖u‖ = 1 := by
  have h := IsUltrametricDist.norm_add_le_max u v
  have g := IsUltrametricDist.norm_add_le_max (u + v) (-v)
  rw [add_neg_cancel_right, norm_neg] at g
  constructor
  · intro e
    rw [e, max_eq_left hv.le] at g
    exact le_antisymm g (by
      by_contra! lt
      exact (max_lt_iff.mpr ⟨lt, hv⟩).not_ge (e.ge.trans h))
  · intro e
    rw [e, max_eq_left hv.le] at h
    exact le_antisymm h (by
      by_contra! lt
      exact (max_lt_iff.mpr ⟨lt, hv⟩).not_ge (e.ge.trans g))

theorem ordinary_pair_iff {u v : K} (hd : ‖u * v‖ < 1) :
    ‖u + v‖ = 1 ↔ (‖u‖ = 1 ∧ ‖v‖ < 1) ∨ (‖v‖ = 1 ∧ ‖u‖ < 1) := by
  rw [norm_mul] at hd
  constructor
  · intro ht
    by_cases hv : ‖v‖ < 1
    · exact Or.inl ⟨(add_small hv).mp ht, hv⟩
    have hu : ‖u‖ < 1 := by
      by_contra! h
      exact hd.not_ge (one_le_mul_of_one_le_of_one_le h (le_of_not_gt hv))
    rw [add_comm] at ht
    exact Or.inr ⟨(add_small hu).mp ht, hu⟩
  · rintro (⟨hu,hv⟩ | ⟨hv,hu⟩)
    · exact (add_small hv).mpr hu
    · rw [add_comm]
      exact (add_small hu).mpr hv

variable [IsAlgClosed K] [CharZero K]

theorem ordinary_trace_iff {t d : K} (hd : ‖d‖ < 1) :
    ‖t‖ = 1 ↔ ∃! u : K, ‖u‖ = 1 ∧ u ^ 2 - t * u + d = 0 ∧ ‖t - u‖ < 1 := by
  constructor
  · intro ht
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4 * d) (by decide : 0 < (2 : ℕ))
    have build (u v : K) (hs : u + v = t) (hp : u * v = d)
        (hu : ‖u‖ = 1) (hv : ‖v‖ < 1) :
        ∃! w : K, ‖w‖ = 1 ∧ w ^ 2 - t * w + d = 0 ∧ ‖t - w‖ < 1 := by
      rw [← hs, ← hp]
      refine ⟨u, ⟨hu, by ring, by simpa using hv⟩, ?_⟩
      rintro w ⟨hw,root,_⟩
      have hf : (w - u) * (w - v) = 0 := by linear_combination root
      rcases mul_eq_zero.mp hf with e | e
      · exact sub_eq_zero.mp e
      · rw [sub_eq_zero.mp e] at hw
        exact (hv.ne hw).elim
    have hs : (t + r) / 2 + (t - r) / 2 = t := by ring
    have hp : (t + r) / 2 * ((t - r) / 2) = d := by
      linear_combination -hr / 4
    rcases (ordinary_pair_iff (u := (t + r) / 2) (v := (t - r) / 2)
      (by rw [hp]; exact hd)).mp (by rw [hs]; exact ht) with ⟨hu,hv⟩ | ⟨hv,hu⟩
    · exact build _ _ hs hp hu hv
    · exact build _ _ ((add_comm _ _).trans hs) ((mul_comm _ _).trans hp) hv hu
  · rintro ⟨u,⟨hu,_,hv⟩,_⟩
    simpa using (add_small hv).mpr hu

theorem matrix_ordinary_trace_iff {M : Matrix (Fin 2) (Fin 2) K} (hd : ‖M.det‖ < 1) :
    ‖M.trace‖ = 1 ↔ ∃! u : K, ‖u‖ = 1 ∧ u ^ 2 - M.trace * u + M.det = 0 ∧
      ‖M.trace - u‖ < 1 :=
  ordinary_trace_iff hd

end Q484.Katz
