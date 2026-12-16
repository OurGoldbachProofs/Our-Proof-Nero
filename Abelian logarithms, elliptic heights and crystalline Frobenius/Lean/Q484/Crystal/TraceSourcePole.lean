import Mathlib

namespace Q484.Crystal

variable {L U H P : Type*} [Field L] [Field U] [Algebra L U]
  [SMul H U] [AddGroup P]

theorem trace_source_pole_of_neg (F : P → U →ₐ[L] LaurentSeries L)
    (kernel : H → P) (neg : ∀ a : H, -kernel a ∈ Set.range kernel)
    (u v : U)
    (regular : ∀ q : P, q ≠ 0 → 0 ≤ (F q u).order ∧ 0 ≤ (F q v).order)
    (translate : ∀ (q : P) (a : H) (z : U), (F q (a • z)).order =
      (F (q + kernel a) z).order) :
    ∀ q ∉ Set.range kernel, ∀ a : H,
      0 ≤ (F q (a • u)).order ∧ 0 ≤ (F q (a • v)).order := by
  intro q hq a
  rw [translate q a u, translate q a v]
  apply regular
  intro h
  exact hq ((eq_neg_of_add_eq_zero_left h).symm ▸ neg a)

theorem trace_source_pole_of_kernel {Q : Type*} [AddGroup Q]
    (F : P → U →ₐ[L] LaurentSeries L) (φ : P →+ Q) (kernel : H → P)
    (hk : ∀ a, φ (kernel a) = 0) (full : ∀ q, φ q = 0 → q ∈ Set.range kernel)
    (u v : U)
    (regular : ∀ q : P, q ≠ 0 → 0 ≤ (F q u).order ∧ 0 ≤ (F q v).order)
    (translate : ∀ (q : P) (a : H) (z : U), (F q (a • z)).order =
      (F (q + kernel a) z).order) :
    ∀ q ∉ Set.range kernel, ∀ a : H,
      0 ≤ (F q (a • u)).order ∧ 0 ≤ (F q (a • v)).order := by
  refine trace_source_pole_of_neg F kernel ?_ u v regular translate
  intro a
  exact full _ (by rw [map_neg, hk, neg_zero])

theorem trace_source_pole [Group H] (F : P → U →ₐ[L] LaurentSeries L)
    (kernel : Additive H →+ P) (u v : U)
    (regular : ∀ q : P, q ≠ 0 → 0 ≤ (F q u).order ∧ 0 ≤ (F q v).order)
    (translate : ∀ (q : P) (a : H) (z : U), (F q (a • z)).order =
      (F (q + kernel (Additive.ofMul a)) z).order) :
    ∀ q ∉ Set.range (fun a : H => kernel (Additive.ofMul a)), ∀ a : H,
      0 ≤ (F q (a • u)).order ∧ 0 ≤ (F q (a • v)).order := by
  refine trace_source_pole_of_neg F (fun a : H => kernel (Additive.ofMul a)) ?_
    u v regular translate
  intro a
  exact ⟨a⁻¹, map_neg kernel (Additive.ofMul a)⟩

end Q484.Crystal
