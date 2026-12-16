import Q484.Crystal.QuadraticSpecialize
import Q484.Crystal.GraphInfinite
import Q484.Crystal.GraphShrink
import Q484.Crystal.GraphSpecialize
import Q484.Crystal.GraphModel
import Q484.Crystal.GraphWitnessExist
import Q484.Crystal.PlaneVanish
import Q484.Crystal.ClearedVanish

namespace Q484.Crystal
open Polynomial

/- Specialization on a principal open, preserving the rational formula
and the point-group law. The coefficient algebra is constructed here. -/
universe u
theorem quadratic_graph (k : Type u) [Field k] [IsAlgClosed k] [Infinite k] [DecidableEq k]
    {L : Type u} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    [Algebra k[X] L] [Algebra (RatFunc k) L]
    [IsScalarTower k[X] (RatFunc k) L]
    (W : WeierstrassCurve L) [W.IsElliptic] (hj : W.j = algebraMap k[X] L X)
    (P₀ Q₀ : Bool → MvPolynomial Bool L) (F : AddMonoid.End W.toAffine.Point)
    (good : ∀ᶠ x in Filter.cofinite, onGraph W.toAffine P₀ Q₀ x (F x))
    (b d₀ : ℤ) (rel : ∀ x, F (F x) + b • F x + d₀ • x = 0) :
    ∃ f : k[X], f ≠ 0 ∧ ∀ j : k, f.eval j ≠ 0 →
      ∃ (T : WeierstrassCurve k) (_ : T.IsElliptic), T.j = j ∧
        ∃ (P Q : Bool → MvPolynomial Bool k) (G : AddMonoid.End T.toAffine.Point),
          (∀ᶠ x in Filter.cofinite, onGraph T.toAffine P Q x (G x)) ∧
          G^2 + (b : AddMonoid.End _) * G + (d₀ : AddMonoid.End _) = 0 := by
  let : Infinite W.toAffine.Point := infinite_affine_points W.toAffine
  have inf : Set.Infinite (Set.range F) := graph_infinite_of_finite_kernel F
    (Set.finite_coe_iff.mpr (graph_zero_fibre_finite _ _ _ F good))
  obtain ⟨P,Q,nz,formula⟩ := graph_shrink W.toAffine P₀ Q₀ F good
  obtain ⟨p,q,hp,hq,dp,dq,d⟩ := graph_witness_exist W P Q F inf nz formula
  have eq := plane_dvd_cofinite W _ (planeCleared_cofinite W P Q nz
    (Filter.Eventually.of_forall fun z hz hn => ⟨F z,formula z hz hn⟩))
  obtain ⟨B,hB,W',P',Q',hw,hW,hP,hQ,eq',p',q',hp',hq',dp',dq',d'⟩ :=
    graph_model k W P Q p q hp hq dp dq d eq
  have eP : MvPolynomial.map B.val.toRingHom ∘ P' = P := funext hP
  have eQ : MvPolynomial.map B.val.toRingHom ∘ Q' = Q := funext hQ
  subst W
  have acts : ∀ x y, onGraph (W'.map B.val.toRingHom).toAffine
      (MvPolynomial.map B.val.toRingHom ∘ P') (MvPolynomial.map B.val.toRingHom ∘ Q') x y →
      F x = y := by
    rw [eP,eQ]
    intro x y h
    have hx := formula x h.1 h.2.1
    exact affineCoords_inj _ hx.2.2.1 h.2.2.1
      (funext fun i => (hx.2.2.2 i).trans (h.2.2.2 i).symm)
  obtain ⟨f,hf,hs⟩ := specialize_quadratic k B.val W' P' Q' F acts b d₀ rel
    (fun _ _ he => Subtype.ext he) hj eq' p' q' hp' hq' dp' dq' d'
  refine ⟨f,hf,fun j hn => ?_⟩
  obtain ⟨s,_,he,G,hG,hqG⟩ := hs j hn
  exact ⟨W'.map s,inferInstance,he,_,_,G,hG,hqG⟩

end Q484.Crystal


