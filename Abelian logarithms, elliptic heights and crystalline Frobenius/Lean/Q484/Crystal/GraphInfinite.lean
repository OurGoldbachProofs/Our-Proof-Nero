import Mathlib

namespace Q484.Crystal

variable {G : Type*} [AddCommGroup G]

/-- Each fibre is a translate of the kernel. -/
theorem graph_infinite_of_finite_kernel [Infinite G] (F : AddMonoid.End G)
    (hk : Finite F.ker) : Set.Infinite (Set.range F) := by
  intro hf
  have fibres : ∀ y ∈ Set.range F, {x | F x = y}.Finite := by
    rintro _ ⟨a, rfl⟩
    refine ((Set.finite_coe_iff.mp hk).image (fun x : G => x + a)).subset ?_
    intro x hx
    refine ⟨x - a, ?_, sub_add_cancel x a⟩
    change F (x - a) = 0
    rw [map_sub, show F x = F a from hx, sub_self]
  have h := hf.biUnion fibres
  exact Set.infinite_univ (h.subset (fun x _ =>
    Set.mem_iUnion₂.mpr ⟨F x, Set.mem_range_self x, rfl⟩))

/-- Only the kernel bound for the given nonzero geometric action is needed. -/
theorem graph_infinite_of_nonzero [Infinite G] (F : AddMonoid.End G)
    (hn : F ≠ 0) (kernel : F ≠ 0 → Finite F.ker) : Set.Infinite (Set.range F) :=
  graph_infinite_of_finite_kernel F (kernel hn)

/-- A quadratic relation with surjective constant term gives an explicit
preimage, without dividing by the leading coefficient. -/
theorem graph_surjective_of_quadratic (F : AddMonoid.End G) (a b c : ℤ)
    (hc : c ≠ 0) (mult : ∀ n : ℤ, n ≠ 0 → Function.Surjective (fun x : G => n • x))
    (rel : ∀ x, a • F (F x) + b • F x + c • x = 0) : Function.Surjective F := by
  intro y
  obtain ⟨x, hx⟩ := mult c hc y
  refine ⟨-(a • F x + b • x), ?_⟩
  change c • x = y at hx
  rw [map_neg, map_add, map_zsmul, map_zsmul, ← hx]
  have he := rel x
  calc
    _ = c • x - (a • F (F x) + b • F x + c • x) := by abel
    _ = c • x := by rw [he, sub_zero]

theorem graph_infinite_of_quadratic [Infinite G] (F : AddMonoid.End G) (a b c : ℤ)
    (hc : c ≠ 0) (mult : ∀ n : ℤ, n ≠ 0 → Function.Surjective (fun x : G => n • x))
    (rel : ∀ x, a • F (F x) + b • F x + c • x = 0) : Set.Infinite (Set.range F) := by
  rw [Set.range_eq_univ.mpr (graph_surjective_of_quadratic F a b c hc mult rel)]
  exact Set.infinite_univ

end Q484.Crystal

