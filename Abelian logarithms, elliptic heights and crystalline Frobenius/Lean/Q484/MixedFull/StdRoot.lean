import Q484.Mixed.RootDescent

namespace Q484.Mixed

theorem stdRoot {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra Ω ℂ]
    [IsAlgClosed Ω] {N : ℕ} [NeZero N]
    (hμ : ∀ t : Ωˣ, t ^ N = 1 → ∃ u : Fˣ, Units.map (algebraMap F Ω).toMonoidHom u = t) :
    ∃ ζ : F, algebraMap Ω ℂ (algebraMap F Ω ζ) = ZMod.stdAddChar (1 : ZMod N) ∧ ζ ^ N = 1 := by
  have hp (n : ℕ) : (ZMod.stdAddChar (1 : ZMod N)) ^ n = ZMod.stdAddChar (n : ZMod N) := by
    induction n with
    | zero => simp [AddChar.map_zero_eq_one]
    | succ n ih => rw [pow_succ, ih, Nat.cast_succ, AddChar.map_add_eq_mul]
  have hz : (ZMod.stdAddChar (1 : ZMod N)) ^ N = 1 := by
    rw [hp, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hn : ZMod.stdAddChar (1 : ZMod N) ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne N)] at hz
    exact zero_ne_one hz
  obtain ⟨t, ht⟩ := root_descent (algebraMap Ω ℂ) N (NeZero.ne N)
    (Units.mk0 _ hn) (by apply Units.ext; simpa using hz)
  have he : algebraMap Ω ℂ (t : Ω) = ZMod.stdAddChar (1 : ZMod N) :=
    congrArg (fun x : ℂˣ => (x : ℂ)) ht
  have htN : (t : Ω) ^ N = 1 := by
    apply (algebraMap Ω ℂ).injective
    rw [map_pow, he, hz, map_one]
  obtain ⟨u, hu⟩ := hμ t (by apply Units.ext; simpa using htN)
  have hu' : algebraMap F Ω (u : F) = (t : Ω) := congrArg (fun x : Ωˣ => (x : Ω)) hu
  refine ⟨u, ?_, ?_⟩
  · rw [hu', he]
  · apply (algebraMap F Ω).injective
    rw [map_pow, hu', htN, map_one]

end Q484.Mixed
