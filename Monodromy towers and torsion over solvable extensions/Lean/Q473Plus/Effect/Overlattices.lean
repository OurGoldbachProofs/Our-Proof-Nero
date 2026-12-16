import Mathlib

/-! Enumeration of stable intermediate lattices by finite quotients, §6. -/
namespace Q473Plus.Effect.Overlattices

variable {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
variable {ι : Type*} [Fintype ι]

def candidates (action : ι → Q → Q) : Finset (Finset Q) :=
  (Finset.univ : Finset Q).powerset.filter fun s =>
    0 ∈ s ∧ (∀ x ∈ s, ∀ y ∈ s, x - y ∈ s) ∧ (∀ i, ∀ x ∈ s, action i x ∈ s)

def subgroup (action : ι → Q → Q) (s : Finset Q) (hs : s ∈ candidates action) :
    AddSubgroup Q where
  carrier := (s : Set Q)
  zero_mem' := (Finset.mem_filter.mp hs).2.1
  neg_mem' := by
    intro x hx
    change -x ∈ s
    simpa only [zero_sub] using
      (Finset.mem_filter.mp hs).2.2.1 0 (Finset.mem_filter.mp hs).2.1 x hx
  add_mem' := by
    intro x y hx hy
    change x + y ∈ s
    have hn := (Finset.mem_filter.mp hs).2.2.1 0 (Finset.mem_filter.mp hs).2.1 y hy
    simpa only [zero_sub, sub_neg_eq_add] using
      (Finset.mem_filter.mp hs).2.2.1 x hx (0 - y) hn

variable {L : Type*} [AddCommGroup L]

theorem complete (π : L →+ Q) (A : ι → L → L) (action : ι → Q → Q)
    (compatible : ∀ i x, π (A i x) = action i (π x))
    (M : AddSubgroup L) (contains : π.ker ≤ M)
    (stable : ∀ i x, x ∈ M → A i x ∈ M) :
    ∃ s, ∃ hs : s ∈ candidates action, (subgroup action s hs).comap π = M := by
  classical
  let s := (M.map π : Set Q).toFinset
  have mem (x : Q) : x ∈ s ↔ x ∈ M.map π := by
    unfold s
    exact Set.mem_toFinset
  have hs : s ∈ candidates action := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (mem 0).mpr (M.map π).zero_mem, ?_, ?_⟩
    · intro x hx y hy
      exact (mem _).mpr ((M.map π).sub_mem ((mem _).mp hx) ((mem _).mp hy))
    · intro i x hx
      obtain ⟨y, hy, rfl⟩ := (mem x).mp hx
      exact (mem _).mpr ⟨A i y, stable i y hy, compatible i y⟩
  refine ⟨s, hs, ?_⟩
  ext x
  change π x ∈ s ↔ x ∈ M
  rw [mem]
  constructor
  · rintro ⟨y, hy, he⟩
    have hxy : x - y ∈ π.ker := by
      change π (x - y) = 0
      rw [map_sub, he, sub_self]
    simpa only [sub_add_cancel] using M.add_mem (contains hxy) hy
  · exact fun hx => ⟨x, hx, rfl⟩

end Q473Plus.Effect.Overlattices
