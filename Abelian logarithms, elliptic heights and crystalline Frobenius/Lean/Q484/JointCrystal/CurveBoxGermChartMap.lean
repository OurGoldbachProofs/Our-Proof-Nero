import Mathlib

namespace Q484.JointCrystal
variable {A G H K : Type*} [AddCommGroup A] [AddCommGroup G] [AddCommGroup H] [Field K]

def curveBoxGermScaleKernel (κ : K →+ G) (s : K) : K →+ G where
  toFun t := κ (t/s)
  map_zero' := by rw [zero_div,map_zero]
  map_add' x y := by rw [add_div,map_add]

variable (π : G →+ A) (κ : K →+ G) (ρ : H →+ A) (j : K →+ H) (c : H → K)
    (m : A → A → K) (R : A → A → Prop) (e : G ≃+ H) (s : K)
    (hs : s ≠ 0) (ep : ∀ x, ρ (e x) = π x) (ek : ∀ t, e (κ t) = j (s*t))
    (vert : ∀ x t, ρ x ≠ 0 → c (x+j t) = c x+t)
    (law : ∀ x y, ρ x ≠ 0 → ρ y ≠ 0 → R (ρ x) (ρ y) →
      c (x+y) = c x+c y-m (ρ x) (ρ y))

include hs ep ek vert law in
theorem curveBoxGermChartScaled :
    (∀ x t, π x ≠ 0 → c (e (x+κ t))/s = c (e x)/s+t) ∧
    (∀ x y, π x ≠ 0 → π y ≠ 0 → R (π x) (π y) →
      c (e (x+y))/s = c (e x)/s+c (e y)/s-m (π x) (π y)/s) := by
  constructor
  · intro x t hx
    rw [map_add,ek,vert _ _ ((ep x).trans_ne hx),add_div,mul_comm s t,mul_div_cancel_right₀ _ hs]
  · intro x y hx hy hr
    rw [map_add,law _ _ ((ep x).trans_ne hx) ((ep y).trans_ne hy)
      (by rw [ep,ep]; exact hr),ep,ep,sub_div,add_div]

include hs ep ek vert law in
theorem curveBoxGermChartMap (ki : Function.Injective κ)
    (ker : ∀ x, π x = 0 ↔ ∃ t, κ t = x) :
    let κ' := curveBoxGermScaleKernel κ s
    Function.Injective κ' ∧ (∀ x, π x = 0 ↔ ∃ t, κ' t = x) ∧
      (∀ t, e (κ' t) = j t) ∧
      (∀ x t, π x ≠ 0 → c (e (x+κ' t)) = c (e x)+t) ∧
      (∀ x y, π x ≠ 0 → π y ≠ 0 → R (π x) (π y) →
        c (e (x+y)) = c (e x)+c (e y)-m (π x) (π y)) := by
  intro κ'
  have ek' (t : K) : e (κ' t) = j t := by
    change e (κ (t/s)) = j t
    rw [ek,mul_comm,div_mul_cancel₀ _ hs]
  refine ⟨?_,?_,ek',?_,?_⟩
  · intro t u h
    have he : t/s = u/s := ki h
    simpa only [div_mul_cancel₀ _ hs] using congrArg (fun a : K => a*s) he
  · intro x
    rw [ker]
    constructor
    · rintro ⟨t,rfl⟩
      refine ⟨t*s,?_⟩
      change κ (t*s/s) = κ t
      rw [mul_div_cancel_right₀ _ hs]
    · rintro ⟨t,rfl⟩
      exact ⟨t/s,rfl⟩
  · intro x t hx
    rw [map_add,ek',vert _ _ ((ep x).trans_ne hx)]
  · intro x y hx hy hr
    rw [map_add,law _ _ ((ep x).trans_ne hx) ((ep y).trans_ne hy)
      (by rw [ep,ep]; exact hr),ep,ep]

end Q484.JointCrystal
