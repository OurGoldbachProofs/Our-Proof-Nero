import Mathlib

namespace Q484.Crystal
open Filter

variable {P L U : Type*} [Infinite P] [Field L] [Field U]

theorem trace_germ_hom_injective (g : U →+* Germ (cofinite : Filter P) L) :
    Function.Injective g := g.injective

theorem trace_eval_germ (ev : U → P → L)
    (sub : ∀ x y, ∀ᶠ p in cofinite, ev (x - y) p = ev x p - ev y p)
    (finiteZeros : ∀ x, x ≠ 0 → {p | ev x p = 0}.Finite) :
    Function.Injective (fun x => (ev x : Germ (cofinite : Filter P) L)) := by
  intro x y h
  by_contra hxy
  have he : ev x =ᶠ[cofinite] ev y := Germ.coe_eq.mp h
  have hn : ∀ᶠ p in cofinite, ev (x - y) p ≠ 0 := by
    rw [Filter.eventually_cofinite]
    simpa using finiteZeros (x - y) (sub_ne_zero.mpr hxy)
  obtain ⟨p, hp, hs, hne⟩ := (he.and ((sub x y).and hn)).exists
  exact hne (by rw [hs, hp, sub_self])

theorem trace_eval_germ_of_mul (ev : U → P → L)
    (sub : ∀ x y, ∀ᶠ p in cofinite, ev (x - y) p = ev x p - ev y p)
    (mul : ∀ x y, ∀ᶠ p in cofinite, ev (x * y) p = ev x p * ev y p)
    (one : ∀ᶠ p in cofinite, ev 1 p = 1) :
    Function.Injective (fun x => (ev x : Germ (cofinite : Filter P) L)) := by
  apply trace_eval_germ ev sub
  intro x hx
  have hn : ∀ᶠ p in cofinite, ev x p ≠ 0 := by
    filter_upwards [mul x x⁻¹, one] with p hp h1
    intro he
    rw [mul_inv_cancel₀ hx, h1, he, zero_mul] at hp
    exact one_ne_zero hp
  rw [Filter.eventually_cofinite] at hn
  simpa using hn

end Q484.Crystal
