import Q484.Crystal.PlaneFinite
import Q484.Crystal.PlaneNormalForm

namespace Q484.Crystal
open MvPolynomial

theorem affine_action_faithful {k G O : Type*} [Field k] [AddCommGroup G]
    [Infinite G] [Ring O] (act : O →+* AddMonoid.End G)
    (U : Set G) (hU : Uᶜ.Finite) (h0 : (0 : G) ∉ U)
    (c : G → Bool → k) (hc : Set.InjOn c U)
    (h f : Polynomial k) (hh : h.natDegree ≤ 1) (hf : f.natDegree = 3)
    (curve : ∀ z ∈ U, c z true ^ 2 + h.eval (c z false) * c z true = f.eval (c z false))
    (formula : ∀ u : O, u ≠ 0 → ∃ Q : Bool → MvPolynomial Bool k,
      (∀ l, ∃ z ∈ U, eval (c z) (Q l) ≠ 0) ∧
      ∀ x ∈ U, (∀ l, eval (c x) (Q l) ≠ 0) → act u x ∈ U) :
    Function.Injective act := by
  intro a b hab
  by_contra hne
  obtain ⟨Q,nonzero,form⟩ := formula (a-b) (sub_ne_zero.mpr hne)
  have good := plane_cofinite_denominators U hU c hc h f hh hf curve Q (by
    intro l
    obtain ⟨A,B,he⟩ := plane_normal_form h f (Q l)
    refine ⟨A,B,?_,fun z hz => he (c z) (curve z hz)⟩
    obtain ⟨z,hz,hn⟩ := nonzero l
    by_contra! e
    apply hn
    rw [he (c z) (curve z hz),e.1,e.2]
    simp)
  obtain ⟨x,hx⟩ := good.exists_notMem
  obtain ⟨hu,hd⟩ := not_not.mp (show ¬ ¬ (x ∈ U ∧ ∀ i, eval (c x) (Q i) ≠ 0) from hx)
  have hy := form x hu hd
  rw [map_sub,hab,sub_self] at hy
  exact h0 hy

end Q484.Crystal
