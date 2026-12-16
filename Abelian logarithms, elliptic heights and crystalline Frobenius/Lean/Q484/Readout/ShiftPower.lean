import Q484.Readout.ShiftIdeal

namespace Q484.Readout

theorem shiftIdeal_pow_le {F J : Type} [Field F] [NumberField F] (T : J → F) (t : ℕ) :
    (shiftIdeal 0 T) ^ t ≤ shiftIdeal 0 (fun x : Fin t → J => ∏ i, T (x i)) := by
  induction t with
  | zero =>
    rw [pow_zero, Submodule.one_le, mem_shiftIdeal]
    intro x
    exact ⟨1, by simp⟩
  | succ t ih =>
    rw [pow_succ', Submodule.mul_le]
    intro a ha b hb
    rw [mem_shiftIdeal] at ha ⊢
    have hb' := ih hb
    rw [mem_shiftIdeal] at hb'
    intro x
    obtain ⟨u, hu⟩ := ha (x 0)
    obtain ⟨v, hv⟩ := hb' (fun i => x i.succ)
    refine ⟨u * v, ?_⟩
    simp only [pow_zero, one_mul] at hu hv ⊢
    rw [Fin.prod_univ_succ, map_mul, ← hu, ← hv]
    ac_rfl

end Q484.Readout
