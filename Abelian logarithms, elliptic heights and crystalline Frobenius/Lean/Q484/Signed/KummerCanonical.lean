import Q484.Signed.KummerCocycles
import Q484.Signed.KummerTrivialSubgroup
import Q484.Signed.KummerPrimaryClass

namespace Q484.Signed

variable {G E M ι : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup E] [DistribMulAction G E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    {D : ι → Type*} [∀ v, Group (D v)] {L : ι → Type*} [∀ v, AddCommGroup (L v)]
    [∀ v, DistribMulAction (D v) (L v)]
    (res : ∀ v, D v →* G) (inc : ∀ v, E →+ L v) (tors : M →+ E)

def kummerSelmerGroup : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range) :=
  (signedCocycles G M ⊓ kummerTorsTrivialSubgroup res inc tors).map
    (QuotientAddGroup.mk' (signedCoboundary G M).range)

def kummerShaGroup (p : ℕ) : AddSubgroup ((G → E) ⧸ (signedCoboundary G E).range) :=
  (signedCocycles G E ⊓ kummerTrivialSubgroup res inc).map
    (QuotientAddGroup.mk' (signedCoboundary G E).range) ⊓ galoisPrimary p _

theorem kummerSelmerGroup_iff [ContinuousSMul G M]
    (equiv : ∀ v (g : D v) x, inc v (res v g • x) = g • inc v x)
    (ht : ∀ (g : G) m, tors (g • m) = g • tors m) (b : G → M) :
    QuotientAddGroup.mk b ∈ kummerSelmerGroup res inc tors ↔
      Continuous b ∧ (∀ g h, b (g*h) = b g + g • b h) ∧
      kummerLocallyTrivial res inc (fun g => tors (b g)) := by
  unfold kummerSelmerGroup
  rw [signed_mk_mem_map_iff _ (le_inf (signedCoboundary_le_cocycles G M)
    (signedCoboundary_le_kummerTorsTrivialSubgroup res inc tors equiv ht))]
  exact and_assoc

theorem kummerShaGroup_iff [ContinuousSMul G E]
    (equiv : ∀ v (g : D v) x, inc v (res v g • x) = g • inc v x) (p : ℕ) (b : G → E) :
    QuotientAddGroup.mk b ∈ kummerShaGroup res inc p ↔
      Continuous b ∧ (∀ g h, b (g*h) = b g + g • b h) ∧
        kummerLocallyTrivial res inc b ∧
        ∃ (n : ℕ) (z : E), ∀ g : G, p ^ n • b g = g • z - z := by
  unfold kummerShaGroup
  rw [AddSubgroup.mem_inf, signed_mk_mem_map_iff _ (le_inf (signedCoboundary_le_cocycles G E)
    (signedCoboundary_le_kummerTrivialSubgroup res inc equiv)), kummer_primary_class]
  rw [AddSubgroup.mem_inf, and_assoc]
  exact and_assoc

end Q484.Signed
