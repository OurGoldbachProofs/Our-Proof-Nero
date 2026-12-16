import Mathlib

namespace Q484.Rank

variable {ι D V : Type*} [Fintype ι] [DivisionRing D] [CharZero D]
  [AddCommGroup V] [Module D V]

/- A left D-basis in rationalized points admits no nonzero row relation,
even after multiplying the relation by a positive integer. -/
theorem independent_row_of_multiple {v : ι → V} (hi : LinearIndependent D v)
    {c : ι → D} {n : ℕ} (hn : 0 < n)
    (h : n • (∑ i, c i • v i) = 0) : c = 0 := by
  rw [← Nat.cast_smul_eq_nsmul D] at h
  have hnD : (n : D) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hz := (smul_eq_zero.mp h).resolve_left hnD
  funext i
  exact Fintype.linearIndependent_iff.mp hi c hz i

/- Paper §11, line 4160, also used in the argument at lines 4635–4639.
G is the ambient product, H the cyclic
closure, K its identity component and π the map to its finite component
group. The geometric input detect is still required from complete
reducibility over the base field, vanishing of cross-factor maps and
evaluation of the resulting row on rationalized points. -/
theorem component_eq_top_of_independent
    {G C : Type*} [AddCommGroup G] [AddCommGroup C] [Finite C]
    {H K : AddSubgroup G} (x : H) (π : H →+ C)
    (hker : ∀ y : H, π y = 0 → (y : G) ∈ K)
    {v : ι → V} (hi : LinearIndependent D v)
    (detect : K ≠ ⊤ → ∃ c : ι → D, c ≠ 0 ∧
      ∀ n : ℕ, n • (x : G) ∈ K → n • (∑ i, c i • v i) = 0) :
    K = ⊤ := by
  by_contra hproper
  obtain ⟨c, hc, hrow⟩ := detect hproper
  have hmem := hker (addOrderOf (π x) • x) (by
    rw [map_nsmul, addOrderOf_nsmul_eq_zero])
  exact hc (independent_row_of_multiple hi (addOrderOf_pos (π x))
    (hrow _ hmem))

/- §11, line 4160. The family maps consists of the base-field morphisms
on geometric points. The detector is the geometric input obtained by
applying Milne, Abelian varieties, Prop. 12.1, then projecting a complement
up to isogeny and clearing denominators. The row formula expresses the
action of those morphisms on the rationalized group. -/
theorem component_eq_top_of_detector
    {P C : Type*} [AddCommGroup P] [AddCommGroup C] [Finite C]
    {H K : AddSubgroup (ι → P)} (x : H) (π : H →+ C)
    (hker : ∀ y : H, π y = 0 → (y : ι → P) ∈ K)
    (r : P →+ V) (hi : LinearIndependent D (fun i => r ((x : ι → P) i)))
    (maps : Set ((ι → P) →+ P))
    (detector : K ≠ ⊤ → ∃ f ∈ maps, f ≠ 0 ∧ ∀ y ∈ K, f y = 0)
    (row : ∀ f ∈ maps, f ≠ 0 → ∃ c : ι → D, c ≠ 0 ∧
      ∀ y : ι → P, r (f y) = ∑ i, c i • r (y i)) :
    K = ⊤ := by
  refine component_eq_top_of_independent x π hker hi ?_
  intro hproper
  obtain ⟨f, hf, hne, hkill⟩ := detector hproper
  obtain ⟨c, hc, heval⟩ := row f hf hne
  refine ⟨c, hc, ?_⟩
  intro n hn
  have h := congrArg r (hkill _ hn)
  rw [map_nsmul, map_nsmul, heval, map_zero] at h
  exact h

end Q484.Rank
