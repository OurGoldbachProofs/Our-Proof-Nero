import Mathlib

namespace Q473Plus.Cad

variable {k L V ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
  [LieRing V] [LieAlgebra k V]

/-- After restricting scalars to the ground field, pull the local ideal
back to the rational Lie algebra. Every retained minimal ideal meets
this pullback trivially. -/
theorem retained_disjoint (f : L →ₗ⁅k⁆ V) (N : LieIdeal k V)
    (I : ι → LieIdeal k L) (ha : ∀ i, IsAtom (I i))
    (hn : ∀ i, ¬ I i ≤ LieIdeal.comap f N)
    (hc : ∀ x ∈ (⨆ i, I i), (∀ y ∈ (⨆ i, I i), ⁅x,y⁆ = (0 : L)) → x = 0)
    (x : L) (hx : x ∈ (⨆ i, I i)) (hfx : f x ∈ N) : x = 0 := by
  apply hc x hx
  intro y hy
  refine LieSubmodule.iSup_induction I (motive := fun z => ⁅x,z⁆ = (0 : L)) hy ?_ ?_ ?_
  · intro i z hz
    have hbot : I i ⊓ LieIdeal.comap f N = ⊥ := by
      apply ((ha i).ne_iff_eq_bot inf_le_left).mp
      exact fun h => hn i (inf_eq_left.mp h)
    have hmem : ⁅x,z⁆ ∈ I i ⊓ LieIdeal.comap f N := by
      refine ⟨(I i).lie_mem hz, ?_⟩
      rw [← lie_skew, ← neg_lie]
      exact (LieIdeal.comap f N).lie_mem hfx
    rw [hbot] at hmem
    exact (LieSubmodule.mem_bot _).mp hmem
  · exact lie_zero x
  · intro a b h1 h2
    rw [lie_add, h1, h2, zero_add]

theorem trivial_on_retained (f : L →ₗ⁅k⁆ V) (N : LieIdeal k V)
    (I : ι → LieIdeal k L) (ha : ∀ i, IsAtom (I i))
    (hn : ∀ i, ¬ I i ≤ LieIdeal.comap f N)
    (hc : ∀ x ∈ (⨆ i, I i), (∀ y ∈ (⨆ i, I i), ⁅x,y⁆ = (0 : L)) → x = 0)
    (A : L → L) (hs : ∀ x ∈ (⨆ i, I i), A x ∈ (⨆ i, I i))
    (hd : ∀ x, f x - f (A x) ∈ N) :
    ∀ x ∈ (⨆ i, I i), A x = x := by
  intro x hx
  symm
  apply sub_eq_zero.mp
  apply retained_disjoint f N I ha hn hc _ ((⨆ i, I i).sub_mem hx (hs x hx))
  rw [map_sub]
  exact hd x

end Q473Plus.Cad
