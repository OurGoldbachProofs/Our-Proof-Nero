import Q484.Mixed.Independence

namespace Q484.Mixed

/-- A relation modulo the radical of the cyclic subgroup survives under
the homomorphism on units induced by scalar extension. -/
theorem independent_descent {F K T : Type} [Field F] [Field K] [Algebra F K] [Fintype T]
    {u : Kˣ} {a : T → Kˣ} (h : independentModP u a)
    (v : Fˣ) (hv : algebraMap F K (v : F) = (u : K))
    (b : T → Fˣ) (hb : ∀ i, algebraMap F K (b i : F) = (a i : K)) :
    independentModP v b := by
  let φ := Units.map (algebraMap F K).toMonoidHom
  have hv' : φ v = u := Units.ext hv
  have hb' (i : T) : φ (b i) = a i := Units.ext (hb i)
  intro m n hn k hk
  apply h m n hn k
  simpa only [map_pow, map_prod, map_zpow, hv', hb'] using congrArg φ hk

end Q484.Mixed
