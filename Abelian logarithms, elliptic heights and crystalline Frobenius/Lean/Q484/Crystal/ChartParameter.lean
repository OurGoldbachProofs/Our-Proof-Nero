import Q484.Crystal.CoverOpen

namespace Q484.Crystal

/-- A nonzero function vanishing at a rational point of an integral
chart is transcendental over the field of constants. -/
theorem transcendental_chart_parameter {k R : Type*} [Field k] [CommRing R]
    [IsDomain R] [Algebra k R] (x : R →ₐ[k] k) (z : R)
    (hn : z ≠ 0) (hz : x z = 0) : Transcendental k z := by
  intro h
  obtain ⟨d,hd,hy⟩ := open_of_integral_denominator (k := k) z hn h.isIntegral
  exact hy x.toRingHom (by change x (algebraMap k R d) ≠ 0; simpa using hd) hz

/-- A fixed underlying elliptic curve and a pair of torsion points
determine at most one point of a fine level chart. -/
theorem finite_level_fibres {k X : Type*} (j : X → k)
    (T : k → Type*) [∀ b, Finite (T b)]
    (basis : ∀ b, {x : X // j x = b} → T b × T b)
    (rigid : ∀ b, Function.Injective (basis b)) (b : k) :
    Set.Finite {x : X | j x = b} :=
  Finite.of_injective (basis b) (rigid b)

end Q484.Crystal
