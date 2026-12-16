import Mathlib

namespace Q484.Crystal
open Polynomial

theorem j_spread {k B L : Type*} [Field k] [CommRing B] [Field L]
    [Algebra k[X] B] [Algebra k[X] L] (g : B →ₐ[k[X]] L)
    (hg : Function.Injective g) (W : WeierstrassCurve B) [W.IsElliptic]
    (h : (W.map g.toRingHom).j = algebraMap k[X] L X)
    (s : B →+* k) (j : k) (hs : ∀ p : k[X], s (algebraMap k[X] B p) = p.eval j) :
    (W.map s).j = j := by
  have he : W.j = algebraMap k[X] B X := by
    apply hg
    rw [g.commutes]
    rw [WeierstrassCurve.map_j] at h
    exact h
  rw [WeierstrassCurve.map_j, he, hs, eval_X]

end Q484.Crystal
