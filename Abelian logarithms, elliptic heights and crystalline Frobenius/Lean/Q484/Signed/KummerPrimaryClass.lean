import Q484.Signed.KummerActual
import Q484.Signed.Restriction

namespace Q484.Signed

theorem kummer_primary_class {G E : Type*} [Group G] [AddCommGroup E]
    [DistribMulAction G E] (p : ℕ) (b : G → E) :
    QuotientAddGroup.mk b ∈ galoisPrimary p ((G → E) ⧸ (signedCoboundary G E).range) ↔
      ∃ (n : ℕ) (z : E), ∀ g : G, p ^ n • b g = g • z - z := by
  let q := QuotientAddGroup.mk' (signedCoboundary G E).range
  change (∃ n : ℕ, p ^ n • q b = 0) ↔ _
  constructor
  · rintro ⟨n,hn⟩
    rw [← map_nsmul] at hn
    obtain ⟨z,hz⟩ := (QuotientAddGroup.eq_zero_iff _).mp hn
    exact ⟨n,z,fun g => (congrFun hz g).symm⟩
  · rintro ⟨n,z,hz⟩
    refine ⟨n,?_⟩
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨z,funext (fun g => (hz g).symm)⟩

end Q484.Signed
