import Q484.Compression.Tile

namespace Q484.Compression

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse tiling reads the original cube coordinate by remainder. -/
theorem tileEquiv_residue (N d : ℕ) (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (u : Fin d) (x : ι → Fin N) (i : ι) :
    ((tileEquiv N d q hq (u, x)).val.2 i).val % N = (x i).val := by
  exact congrArg (fun z : Fin d × (ι → Fin N) => (z.2 i).val)
    ((tileEquiv N d q hq).symm_apply_apply (u, x))

theorem frequency_base_zmod (N : ℕ) (b : ℤ) (a : ℕ) :
    (((N : ℤ) * b + a : ℤ) : ZMod N) = (a : ZMod N) := by
  simp

/-- Integer base translations by N and tiling leave the character label unchanged. -/
theorem tileEquiv_frequency_zmod (N d : ℕ) (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (u : Fin d) (x : ι → Fin N) (b : ι → ℤ) (i : ι) :
    (((N : ℤ) * b i + ((tileEquiv N d q hq (u, x)).val.2 i).val : ℤ) : ZMod N) =
      ((x i).val : ZMod N) := by
  rw [frequency_base_zmod, ← tileEquiv_residue N d q hq u x i]
  exact (ZMod.natCast_mod _ _).symm

end Q484.Compression
