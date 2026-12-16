import Q484.Mixed.NormalizedLog

namespace Q484.Mixed

theorem NormalizedLog.restrict {K F L : Type} [Field K] [Field F] [Algebra F K]
    [NontriviallyNormedField L] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    {p : ℕ} {f : Kˣ →* Multiplicative L}
    (h : NormalizedLog p (algebraMap K L) f) :
    NormalizedLog p (algebraMap F L)
      (f.comp (Units.map (algebraMap F K).toMonoidHom)) := by
  unfold NormalizedLog at h ⊢
  filter_upwards [h] with d hd
  intro x z hx
  apply hd (Units.map (algebraMap F K).toMonoidHom x) z
  change algebraMap K L (algebraMap F K (x : F)) = _
  rw [← IsScalarTower.algebraMap_apply F K L]
  exact hx

end Q484.Mixed
