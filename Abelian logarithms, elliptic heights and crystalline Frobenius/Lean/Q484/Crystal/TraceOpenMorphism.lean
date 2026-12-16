import Q484.Crystal.TraceLocalizationEval
import Q484.Crystal.TraceOpenPullback
import Q484.Crystal.AvoidVertical

namespace Q484.Crystal
open Filter MvPolynomial
variable {B L : Type*} [CommRing B] [Field L]

noncomputable def traceRingCoords (W : WeierstrassCurve.Affine B) : Bool → W.CoordinateRing :=
  fun b => if b then AdjoinRoot.root W.polynomial else AdjoinRoot.of W.polynomial Polynomial.X

theorem trace_open_of_morphism (i : B →+* L) (W : WeierstrassCurve.Affine B)
    (d : W.CoordinateRing) (A : Type*) [CommRing A] [Algebra B A]
    [Algebra W.CoordinateRing A] [IsScalarTower B W.CoordinateRing A]
    [IsLocalization.Away d A] (S Y : Bool → A)
    (hx : S false = pdLocX W A) (hy : S true = pdLocY W A)
    (E V : WeierstrassCurve L) (he : E = W.map i)
    (q : E.toAffine.Point → V.toAffine.Point)
    (D : MvPolynomial Bool B) (hd : d = aeval (traceRingCoords W) D)
    (t : E.toAffine.Point) (ht : t ≠ 0)
    (htd : eval (affineCoords E.toAffine t) (map i D) ≠ 0)
    (action : ∀ (x : E.toAffine.Point), x ≠ 0 → ∀ f : A →+* L,
      (∀ z, f (algebraMap B A z) = i z) → f ∘ S = affineCoords E.toAffine x →
      q x ≠ 0 ∧ f ∘ Y = affineCoords V.toAffine (q x)) :
    TraceOpenPullback S i Y E V q := by
  subst E
  filter_upwards [affine_polynomial_cofinite _ _ t ht htd] with x hx'
  cases x with
  | zero => exact (hx'.1 rfl).elim
  | some u v h =>
    obtain ⟨g,hg,gu,gv,lift⟩ := traceLocalizationEval i W d A u v h.1
    have coords : g ∘ traceRingCoords W = affineCoords (W.map i).toAffine (.some u v h) := by
      funext b
      cases b
      · exact gu
      · exact gv
    have hn := hx'.2
    rw [eval_map] at hn
    have hgd : g d ≠ 0 := by
      rw [hd,trace_eval_chart _ i g hg,coords]
      exact hn
    obtain ⟨f,hf,fu,fv⟩ := lift hgd
    have fs : f ∘ S = affineCoords (W.map i).toAffine (.some u v h) := by
      funext b
      cases b
      · exact (congrArg f hx).trans fu
      · exact (congrArg f hy).trans fv
    obtain ⟨nq,eq⟩ := action _ hx'.1 f hf fs
    exact ⟨hx'.1,nq,f,hf,fs,eq⟩

end Q484.Crystal

