import Q484.Signed.LocalKummerTate

namespace Q484.Signed
open scoped TensorProduct

/-- Rational points and p-primary torsion inside the geometric point group.
The last condition is the local Selmer condition on division cocycles. -/
structure KummerDivision (p : ℕ) (G M P E : Type*) [Group G] [AddCommGroup M]
    [DistribMulAction G M] [AddCommGroup P] [AddCommGroup E] [DistribMulAction G E]
    (S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range)) where
  tors : M →+ E
  point : P →+ E
  tors_inj : Function.Injective tors
  point_inj : Function.Injective point
  equivariant : ∀ (g : G) m, tors (g • m) = g • tors m
  primary : ∀ y : E, y ∈ tors.range ↔ ∃ n : ℕ, p ^ n • y = 0
  rational : ∀ y : E, y ∈ point.range ↔ ∀ g : G, g • y = y
  divide : ∀ (n : ℕ) x, ∃ y : E, p ^ n • y = point x
  local_mem : ∀ (n : ℕ) (x : P) (y : E) (c : G → M), p ^ n • y = point x →
    (∀ g : G, tors (c g) = g • y - y) → QuotientAddGroup.mk c ∈ S

namespace KummerDivision
variable {p : ℕ} {G M P E : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    [AddCommGroup P] [AddCommGroup E] [DistribMulAction G E]
    {S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range)}
    (D : KummerDivision p G M P E S)

theorem fixed_point (x : P) (g : G) : g • D.point x = D.point x :=
  (D.rational _).mp ⟨x, rfl⟩ g

theorem lift_cocycle (n : ℕ) (x : P) :
    ∃ (y : E) (c : G → M), p ^ n • y = D.point x ∧
      ∀ g : G, D.tors (c g) = g • y - y := by
  obtain ⟨y, hy⟩ := D.divide n x
  have h (g : G) : ∃ m, D.tors m = g • y - y := by
    apply (D.primary _).mpr
    refine ⟨n, ?_⟩
    rw [smul_sub, smul_comm (p ^ n) g, hy, D.fixed_point, sub_self]
  choose c hc using h
  exact ⟨y, c, hy, hc⟩

theorem cocycle {y : E} {c : G → M} (h : ∀ g : G, D.tors (c g) = g • y - y)
    (g k : G) : c (g*k) = c g + g • c k := by
  apply D.tors_inj
  rw [map_add, D.equivariant, h, h, h, mul_smul, smul_sub]
  abel

theorem unique_class {n : ℕ} {x : P} {y z : E} {c b : G → M}
    (hy : p ^ n • y = D.point x) (hz : p ^ n • z = D.point x)
    (hc : ∀ g : G, D.tors (c g) = g • y - y)
    (hb : ∀ g : G, D.tors (b g) = g • z - z) :
    (QuotientAddGroup.mk c : (G → M) ⧸ (signedCoboundary G M).range) =
      QuotientAddGroup.mk b := by
  obtain ⟨m, hm⟩ := (D.primary (y-z)).mpr ⟨n, by rw [smul_sub, hy, hz, sub_self]⟩
  apply sub_eq_zero.mp
  change QuotientAddGroup.mk (c - b) = (0 : (G → M) ⧸ (signedCoboundary G M).range)
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨m, ?_⟩
  funext g
  change g • m - m = c g - b g
  apply D.tors_inj
  rw [map_sub, map_sub, D.equivariant, hm, hc, hb, smul_sub]
  abel

theorem compatible_classes :
    ∃ d : ℕ → P →+ S, (∀ x, d 0 x = 0) ∧ (∀ n x, p • d (n+1) x = d n x) ∧
      ∀ (n : ℕ) (x : P) (y : E) (c : G → M), p ^ n • y = D.point x →
        (∀ g : G, D.tors (c g) = g • y - y) → (d n x).val = QuotientAddGroup.mk c := by
  choose y c hy hc using D.lift_cocycle
  let u (n : ℕ) (x : P) : S :=
    ⟨QuotientAddGroup.mk (c n x), D.local_mem n x _ _ (hy n x) (hc n x)⟩
  have spec (n : ℕ) (x : P) (z : E) (b : G → M) (hz : p ^ n • z = D.point x)
      (hb : ∀ g : G, D.tors (b g) = g • z - z) :
      (u n x).val = QuotientAddGroup.mk b :=
    D.unique_class (hy n x) hz (hc n x) hb
  let d (n : ℕ) : P →+ S :=
    { toFun := u n
      map_zero' := by
        apply Subtype.ext
        exact spec n 0 0 0 (by simp) (by intro g; simp)
      map_add' := by
        intro x x'
        apply Subtype.ext
        apply spec n (x + x') (y n x + y n x') (c n x + c n x')
        · rw [smul_add, hy, hy, map_add]
        · intro g
          rw [Pi.add_apply, map_add, hc, hc, smul_add]
          abel }
  refine ⟨d, ?_, ?_, spec⟩
  · intro x
    apply Subtype.ext
    exact spec 0 x (D.point x) 0 (by simp) (by intro g; simp [D.fixed_point])
  · intro n x
    symm
    apply Subtype.ext
    change (u n x).val = p • (QuotientAddGroup.mk' (signedCoboundary G M).range) (c (n+1) x)
    rw [← map_nsmul]
    apply spec n x (p • y (n+1) x) (p • c (n+1) x)
    · rw [← mul_smul, ← pow_succ, hy]
    · intro g
      change D.tors (p • c (n+1) x g) = _
      rw [map_nsmul, hc, smul_sub, smul_comm p g]

end KummerDivision
end Q484.Signed
