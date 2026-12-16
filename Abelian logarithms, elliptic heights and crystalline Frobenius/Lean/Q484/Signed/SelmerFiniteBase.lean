import Q484.Signed.AugmentationFinite
import Q484.Signed.DualGenerator
import Q484.Signed.SelmerDual

namespace Q484.Signed

local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

theorem selmerPrimary (p : ℕ) {G M : Type*} [Group G] [AddCommGroup M]
    [DistribMulAction G M] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace M] [DiscreteTopology M]
    (ht : ∀ x : M, ∃ k : ℕ, p ^ k • x = 0)
    (S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range))
    (cont : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → Continuous c) :
    ∀ s : S, ∃ n : ℕ, p ^ n • s = 0 := by
  classical
  intro s
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective (signedCoboundary G M).range s.val
  have hm : QuotientAddGroup.mk c ∈ S := by
    change (QuotientAddGroup.mk' (signedCoboundary G M).range) c ∈ S
    rw [hc]
    exact s.property
  choose k hk using ht
  let t := (isCompact_range (cont c hm)).finite_of_discrete.toFinset
  have hz : p ^ t.sup k • c = 0 := by
    funext g
    change p ^ t.sup k • c g = 0
    have hmem : c g ∈ t := by
      simpa only [t, Set.Finite.mem_toFinset] using
        (show c g ∈ Set.range c from ⟨g, rfl⟩)
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show k (c g) ≤ t.sup k from Finset.le_sup hmem)
    rw [hl, pow_add, mul_comm, mul_smul, hk, smul_zero]
  refine ⟨t.sup k, Subtype.ext ?_⟩
  change p ^ t.sup k • s.val = 0
  rw [← hc, ← map_nsmul, hz, map_zero]

/-- Pointwise p-primary torsion suffices for automatic linearity into the character group. -/
theorem characterAutomatic_smul (p : ℕ) [Fact p.Prime] {S A : Type*}
    [AddCommGroup S] [AddCommGroup A] [Module ℤ_[p] A] [Module ℤ_[p] (KummerChar S)]
    (ht : ∀ s : S, ∃ n : ℕ, p ^ n • s = 0)
    (f : A →+ KummerChar S) (a : ℤ_[p]) (x : A) :
    f (a • x) = a • f x := by
  apply sub_eq_zero.mp
  apply AddMonoidHom.ext
  intro s
  obtain ⟨n, hn⟩ := ht s
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n a)
  have he : f (a • x) - a • f x =
      (p : ℤ_[p]) ^ n • (f (b • x) - b • f x) := by
    calc
      _ = f ((a - (a.appr n : ℤ_[p])) • x) - (a - (a.appr n : ℤ_[p])) • f x := by
        rw [sub_smul, sub_smul, map_sub, Nat.cast_smul_eq_nsmul,
          Nat.cast_smul_eq_nsmul, map_nsmul]
        abel
      _ = _ := by
        rw [hb, mul_smul, mul_smul, smul_sub, ← Nat.cast_pow,
          Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]
  let ev : KummerChar S →+ AddCircle (1 : ℚ) :=
    { toFun := fun ψ => ψ s
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (f (a • x) - a • f x) = ev 0
  rw [he, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, map_zero]
  change p ^ n • (f (b • x) - b • f x) s = 0
  rw [← map_nsmul, hn, map_zero]

theorem selmerFiniteBase (p : ℕ) [Fact p.Prime] {S B : Type*}
    [AddCommGroup S] [AddCommGroup B]
    [Module ℤ_[p] (KummerChar S)] [Module ℤ_[p] (KummerChar B)]
    [Module (PowerSeries ℤ_[p]) (KummerChar B)]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) (KummerChar B)]
    [Module.Finite (PowerSeries ℤ_[p]) (KummerChar B)]
    (ht : ∀ s : S, ∃ n : ℕ, p ^ n • s = 0)
    (X : B →+ B) (i : S →+ X.ker) (hi : Function.Injective i)
    (hX : ∀ χ : KummerChar B, (PowerSeries.X : PowerSeries ℤ_[p]) • χ = χ.comp X) :
    Module.Finite ℤ_[p] (KummerChar S) := by
  let r := X.ker.subtype.comp i
  have hr : Function.Injective r := Subtype.val_injective.comp hi
  let f := selmerDual (AddCircle (1 : ℚ)) r
  let F : KummerChar B →ₗ[ℤ_[p]] KummerChar S :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := characterAutomatic_smul p ht f }
  apply augmentationFiniteImage F (selmerDual_surjective (AddCircle (1 : ℚ)) r hr)
  intro χ
  rw [hX]
  apply AddMonoidHom.ext
  intro s
  change χ (X (i s).val) = 0
  rw [show X (i s).val = 0 from (i s).property, map_zero]

end Q484.Signed
