import Q484.Crystal.AffineChart

namespace Q484.Crystal
open Filter

variable {L U H : Type*} [Field L] [DecidableEq L] [SMul H U]

theorem trace_pullback_invariant (V W : WeierstrassCurve L)
    (φ : V.toAffine.Point →+ W.toAffine.Point)
    (kernel : H → V.toAffine.Point) (hk : ∀ a, φ (kernel a) = 0)
    (ev : U → V.toAffine.Point → L)
    (hinj : Function.Injective (fun z => (ev z : Germ (cofinite : Filter V.toAffine.Point) L)))
    (tr : ∀ a : H, ∀ z : U, ∀ᶠ P in cofinite, ev (a • z) P = ev z (P + kernel a))
    (x y : U)
    (pull : ∀ᶠ P in cofinite, ev x P = affineCoords W.toAffine (φ P) false ∧
      ev y P = affineCoords W.toAffine (φ P) true) :
    ∀ a : H, a • x = x ∧ a • y = y := by
  intro a
  have inj : Function.Injective (fun P : V.toAffine.Point => P + kernel a) :=
    fun _ _ h => add_right_cancel h
  have shifted : ∀ᶠ P in cofinite,
      ev x (P + kernel a) = affineCoords W.toAffine (φ (P + kernel a)) false ∧
      ev y (P + kernel a) = affineCoords W.toAffine (φ (P + kernel a)) true :=
    inj.tendsto_cofinite.eventually pull
  have he : ∀ᶠ P in cofinite, ev (a • x) P = ev x P ∧ ev (a • y) P = ev y P := by
    filter_upwards [tr a x, tr a y, pull, shifted] with P tx ty hp hs
    rw [map_add, hk, add_zero] at hs
    exact ⟨tx.trans (hs.1.trans hp.1.symm), ty.trans (hs.2.trans hp.2.symm)⟩
  constructor
  · apply hinj
    exact Germ.coe_eq.mpr (he.mono fun _ h => h.1)
  · apply hinj
    exact Germ.coe_eq.mpr (he.mono fun _ h => h.2)

end Q484.Crystal

