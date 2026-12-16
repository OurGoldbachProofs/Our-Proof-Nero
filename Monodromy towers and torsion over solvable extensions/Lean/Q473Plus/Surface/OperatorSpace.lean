import Q473Plus.Surface.ActualLog

namespace Q473Plus.Surface

theorem surface_totally_disconnected (p : ℕ) [Fact p.Prime] :
    TotallyDisconnectedSpace (SurfaceEnd p)ˣ := by
  constructor
  intro S _ hs x hx y hy
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro v
  ext i
  let f := fun g : (SurfaceEnd p)ˣ => g.val v i
  have cf : Continuous f := (continuous_apply i).comp
    ((ContinuousLinearMap.apply ℚ_[p] (Fin 4 → ℚ_[p]) v).continuous.comp Units.continuous_val)
  exact (hs.image f cf.continuousOn).subsingleton (Set.mem_image_of_mem f hx)
    (Set.mem_image_of_mem f hy)

theorem surface_torsion_free (p : ℕ) [Fact p.Prime] :
    Module.IsTorsionFree ℤ_[p] (SurfaceEnd p) :=
  Module.IsTorsionFree.trans_faithfulSMul ℤ_[p] ℚ_[p] (SurfaceEnd p)

theorem surface_continuous_smul (p : ℕ) [Fact p.Prime] :
    ContinuousSMul ℤ_[p] (SurfaceEnd p) := by
  constructor
  have hc : Continuous (fun z : ℤ_[p] × SurfaceEnd p => (z.1 : ℚ_[p])) :=
    continuous_subtype_val.comp continuous_fst
  change Continuous (fun z : ℤ_[p] × SurfaceEnd p => (z.1 : ℚ_[p]) • z.2)
  exact hc.smul continuous_snd

end Q473Plus.Surface

