import Q473Plus.Effect.Hermitian
namespace Q473Plus.Effect.Coleman
open Q473.Polar
variable {R : Type*} [Ring R] [StarRing R] {P : ℕ}

theorem herm_integral (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L)
    (x y : R × R) (hx : x ∈ L.toAddSubgroup.prod L.toAddSubgroup)
    (hy : y ∈ L.toAddSubgroup.prod L.toAddSubgroup) : herm x y ∈ L :=
  L.add_mem (L.mul_mem (hs _ hx.1) hy.1) (L.mul_mem (hs _ hx.2) hy.2)

theorem numerator_divides (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L)
    (s : PolarPrime P) (z : L) (x y : Pairs R)
    (hx : x ∈ (L.toAddSubgroup.prod L.toAddSubgroup).prod (L.toAddSubgroup.prod L.toAddSubgroup))
    (hy : y ∈ (L.toAddSubgroup.prod L.toAddSubgroup).prod (L.toAddSubgroup.prod L.toAddSubgroup)) :
    ∃ w ∈ L, pairHerm (polarNum s.p s.a s.c (skew z.val) x)
      (polarNum s.p s.a s.c (skew z.val) y) = (s.p^2 : ℕ) • w := by
  let E := L.toAddSubgroup.prod L.toAddSubgroup
  let U := polarCore s.p (skew z.val)
  have hu := polarCore_mem s.p (skew z.val) E (skew_stable L hs z) hx
  have hv := polarCore_mem s.p (skew z.val) E (skew_stable L hs z) hy
  have h1 := herm_integral L hs _ _ (polarMix_mem s.a s.c E hu).1
    (polarMix_mem s.a s.c E hv).1
  have h2 := herm_integral L hs _ _ hu.2 hv.2
  have h3 := L.add_mem (herm_integral L hs _ _ hx.1 hy.2) (herm_integral L hs _ _ hx.2 hy.1)
  obtain ⟨u,hu'⟩ := s.root
  obtain ⟨v,hv'⟩ := s.cross
  refine ⟨_,L.add_mem (L.add_mem (L.toAddSubgroup.zsmul_mem h1 u)
    (L.toAddSubgroup.zsmul_mem h2 v)) (L.toAddSubgroup.zsmul_mem h3 s.a),?_⟩
  change pairHerm (polarMix s.a s.c (U x)) (polarMix s.a s.c (U y)) = _
  rw [mixed_herm, hu', hv']
  have cross : herm (U x).1 (U y).2 + herm (U x).2 (U y).1 =
      (s.p^2 : ℕ) • (herm x.1 y.2 + herm x.2 y.1) := core_cross s z.val x y
  rw [cross, mul_smul, mul_smul, smul_comm s.a (s.p^2 : ℕ)]
  simp only [← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_pow, smul_add]
  rfl

end Q473Plus.Effect.Coleman
