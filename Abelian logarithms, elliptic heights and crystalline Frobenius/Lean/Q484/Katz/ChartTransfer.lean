import Q484.Katz.ModelZero
import Q484.Crystal.PlaneVanish
import Q484.Crystal.GraphRegularCharts

namespace Q484.Katz
open Q484.Crystal MvPolynomial Filter
noncomputable section
variable {k : Type*} [Field k] [DecidableEq k] (W : WeierstrassCurve k)

def regularOn (F : AddMonoid.End W.toAffine.Point) (D : Set W.toAffine.Point) : Prop :=
  ∃ q : MvPolynomial Bool k,
    let S := Localization.Away (planeProjection W q)
    let f := algebraMap (planeCoordinateRing W) S
    ∃ g : planeCoordinateRing W →+* S,
      (∀ r : k, g (planeProjection W (C r)) = f (planeProjection W (C r))) ∧
      ∀ x ∈ D, ∃ (hx : x ∈ affineOpen W.toAffine) (hy : F x ∈ affineOpen W.toAffine)
        (v : S →+* k), v.comp f = graph_point_eval W x hx ∧
          v.comp g = graph_point_eval W (F x) hy

set_option maxHeartbeats 900000 in
theorem chart_regular [Infinite k] [IsAlgClosed k] [W.IsElliptic]
    (F : AddMonoid.End W.toAffine.Point) (h : chartEnd W.toAffine F) :
    ∃ D : Set W.toAffine.Point, Dᶜ.Finite ∧ regularOn W F D ∧
      ∃ t ∈ D, ∀ x, x ∈ D ∨ x + t ∈ D := by
  obtain ⟨P,Q,D,hd,hg,ht⟩ := h
  refine ⟨D,hd,?_,ht⟩
  have eq : planeEquation W ∣ planeCleared W (P false) (Q false) (P true) (Q true) := by
    apply plane_dvd_cofinite
    have good : ∀ᶠ x in cofinite, x ∈ D := hd
    filter_upwards [good] with x hx
    obtain ⟨_,hn,hy,he⟩ := hg x hx
    have e : W.toAffine.Equation (affineCoords W.toAffine (F x) false)
        (affineCoords W.toAffine (F x) true) := by
      generalize F x = y at hy ⊢
      cases y with
      | zero => exact (hy rfl).elim
      | some a b hp => exact hp.1
    rw [he false, he true, WeierstrassCurve.Affine.equation_iff] at e
    have hb := hn false
    have hd' := hn true
    field_simp at e
    simp only [planeCleared, map_sub, map_mul, map_add, map_pow, eval_C]
    linear_combination e
  let S := Localization.Away (planeProjection W (Q false * Q true))
  obtain ⟨g,hc,hm⟩ := graphRegularAway (S := S) W W P Q eq
  refine ⟨Q false * Q true,g,hc,?_⟩
  intro x hx
  exact ⟨(hg x hx).1,(hg x hx).2.2.1,graph_evaluation W P Q g hc hm x (F x) (hg x hx)⟩

/-- The realization input only needs agreement on the regular patch. -/
theorem scalars_of_end_ring {K : Type} [NormedField K] [DecidableEq K]
    (W : WeierstrassCurve K) [Infinite K] [IsAlgClosed K] [W.IsElliptic]
    {R : Type*} [Ring R] (act : R →+* AddMonoid.End W.toAffine.Point)
    (realize : ∀ (F : AddMonoid.End W.toAffine.Point) (D : Set W.toAffine.Point),
      Dᶜ.Finite → regularOn W F D →
      ∃ a : R, ∀ x ∈ D, act a x = F x)
    (sb : Function.Surjective (Int.cast : ℤ → R)) :
    ModelData.scalars W := by
  intro F hF
  obtain ⟨D,hd,hr,t,ht,hcover⟩ := chart_regular W F hF
  obtain ⟨a,ha⟩ := realize F D hd hr
  obtain ⟨n,rfl⟩ := sb a
  refine ⟨n,fun x => ?_⟩
  rw [← integerAction_apply]
  have he : act (n : R) = integerAction W.toAffine n := map_intCast act n
  rw [← he]
  rcases hcover x with hx | hx
  · exact (ha x hx).symm
  · have e := ha (x + t) hx
    rw [map_add,map_add,ha t ht] at e
    exact (add_right_cancel e).symm

end
end Q484.Katz
