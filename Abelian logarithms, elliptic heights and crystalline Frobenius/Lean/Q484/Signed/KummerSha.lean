import Q484.Signed.KummerExact
import Q484.Signed.SelmerFiniteBase

namespace Q484.Signed.KummerDivision
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {G M P E : Type*} [Group G] [AddCommGroup M]
    [DistribMulAction G M] [AddCommGroup P] [AddCommGroup E] [DistribMulAction G E]
    {S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range)}
    [TopologicalSpace G] [TopologicalSpace M] [DiscreteTopology M]
    [TopologicalSpace E] [DiscreteTopology E] [ContinuousSMul G E]
    (D : KummerDivision p G M P E S)

theorem push_repr (s : S) (c : G → M) (hc : s.val = QuotientAddGroup.mk c) :
    D.push s = QuotientAddGroup.mk (fun g => D.tors (c g)) := by
  obtain ⟨z, hz⟩ := s
  change z = _ at hc
  subst z
  rfl

theorem torsion_lift (divideAll : ∀ (n : ℕ) (z : E), ∃ y : E, p ^ n • y = z)
    (c : G → E) (hcont : Continuous c)
    (hc : ∀ g h : G, c (g*h) = c g + g • c h)
    (ht : ∃ (n : ℕ) (z : E), ∀ g : G, p ^ n • c g = g • z - z) :
    ∃ (b : G → M) (y : E), Continuous b ∧ (∀ g h : G, b (g*h) = b g + g • b h) ∧
      ∀ g : G, D.tors (b g) = c g - (g • y - y) := by
  classical
  obtain ⟨n, z, hz⟩ := ht
  obtain ⟨y, hy⟩ := divideAll n z
  have hm (g : G) : ∃ m : M, D.tors m = c g - (g • y - y) := by
    apply (D.primary _).mpr
    exact ⟨n, by rw [smul_sub, smul_sub, smul_comm (p ^ n) g, hy, hz, sub_self]⟩
  choose b hb using hm
  refine ⟨b, y, ?_, ?_, hb⟩
  · have hsub : Continuous (fun v : E × E => v.1 - v.2) := continuous_of_discreteTopology
    have hact : Continuous (fun g : G => g • y) := continuous_id.smul continuous_const
    have ht' : Continuous (fun g : G => c g - (g • y - y)) :=
      hsub.comp (hcont.prodMk (hsub.comp (hact.prodMk continuous_const)))
    have hi : Continuous (Function.invFun D.tors) := continuous_of_discreteTopology
    have he : b = Function.invFun D.tors ∘ (fun g : G => c g - (g • y - y)) := by
      funext g
      rw [Function.comp_apply, ← hb]
      exact (Function.leftInverse_invFun D.tors_inj (b g)).symm
    rw [he]
    exact hi.comp ht'
  · intro g h
    apply D.tors_inj
    rw [map_add, D.equivariant, hb, hb, hb, hc, mul_smul, smul_sub, smul_sub]
    abel

variable [CompactSpace G]
    (A : AddSubgroup ((G → E) ⧸ (signedCoboundary G E).range))
    (locallyTrivial : (G → E) → Prop)
    (hlocal : ∀ (c : G → E) (y : E), locallyTrivial c →
      locallyTrivial (fun g => c g - (g • y - y)))
    (hS : ∀ b : G → M, QuotientAddGroup.mk b ∈ S ↔
      Continuous b ∧ (∀ g h : G, b (g*h) = b g + g • b h) ∧
        locallyTrivial (fun g => D.tors (b g)))
    (hA : ∀ c : G → E, QuotientAddGroup.mk c ∈ A ↔
      Continuous c ∧ (∀ g h : G, c (g*h) = c g + g • c h) ∧ locallyTrivial c ∧
        ∃ (n : ℕ) (z : E), ∀ g : G, p ^ n • c g = g • z - z)
    (divideAll : ∀ (n : ℕ) (z : E), ∃ y : E, p ^ n • y = z)

include hS in
theorem selmer_primary_of_division : ∀ s : S, ∃ n : ℕ, p ^ n • s = 0 := by
  refine selmerPrimary p ?_ S (fun b hb => ((hS b).mp hb).1)
  intro m
  obtain ⟨n, hn⟩ := (D.primary (D.tors m)).mp ⟨m, rfl⟩
  exact ⟨n, D.tors_inj (by rw [map_nsmul, hn, map_zero])⟩

include hS hA hlocal divideAll in
theorem push_range_eq_sha : D.push.range = A := by
  apply le_antisymm
  · rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk'_surjective (signedCoboundary G M).range s.val
    change QuotientAddGroup.mk b = s.val at hb
    obtain ⟨hcont, hc, hl⟩ := (hS b).mp (hb.symm ▸ s.property)
    rw [D.push_repr s b hb.symm]
    apply (hA _).mpr
    refine ⟨(show Continuous D.tors from continuous_of_discreteTopology).comp hcont, ?_, hl, ?_⟩
    · intro g h
      rw [hc, map_add, D.equivariant]
    · obtain ⟨n, hn⟩ := D.selmer_primary_of_division locallyTrivial hS s
      have hz : (QuotientAddGroup.mk' (signedCoboundary G M).range) (p ^ n • b) = 0 := by
        rw [map_nsmul]
        change p ^ n • (QuotientAddGroup.mk b : (G → M) ⧸ (signedCoboundary G M).range) = 0
        rw [hb]
        exact congrArg Subtype.val hn
      obtain ⟨m, hm⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
      refine ⟨n, D.tors m, fun g => ?_⟩
      have he : g • m - m = p ^ n • b g := congrFun hm g
      rw [← map_nsmul, ← he, map_sub, D.equivariant]
  · intro a ha
    obtain ⟨c, hca⟩ := QuotientAddGroup.mk'_surjective (signedCoboundary G E).range a
    subst a
    obtain ⟨hcont, hc, hl, ht⟩ := (hA c).mp ha
    obtain ⟨b, y, hbc, hbb, hb⟩ := D.torsion_lift divideAll c hcont hc ht
    have he : (fun g => D.tors (b g)) = c - signedCoboundary G E y := funext hb
    have hs : QuotientAddGroup.mk b ∈ S :=
      (hS b).mpr ⟨hbc, hbb, by rw [he]; exact hlocal c y hl⟩
    refine ⟨⟨QuotientAddGroup.mk b, hs⟩, ?_⟩
    rw [D.push_repr _ b rfl, he]
    let q := QuotientAddGroup.mk' (signedCoboundary G E).range
    have hz : q (signedCoboundary G E y) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨y, rfl⟩
    change q (c - signedCoboundary G E y) = q c
    rw [map_sub, hz, sub_zero]

include hS hA hlocal divideAll in
theorem exact_sha :
    ∃ (f : (P ⊗[ℤ] kummerPrimary p) →+ S) (g : S →+ A), Function.Injective f ∧
      Function.Exact f g ∧ Function.Surjective g ∧ ∀ s, (g s).val = D.push s := by
  have he := D.push_range_eq_sha A locallyTrivial hlocal hS hA divideAll
  obtain ⟨f, hf, hex, hg⟩ := D.exact_image (D.selmer_primary_of_division locallyTrivial hS)
  subst A
  exact ⟨f, D.push.rangeRestrict, hf, hex, hg, fun _ => rfl⟩

end Q484.Signed.KummerDivision
