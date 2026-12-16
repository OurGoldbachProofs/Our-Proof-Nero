import Q484.Crystal.KahlerLocal

namespace Q484.Crystal
open KaehlerDifferential
variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

theorem trace_basis_overlap (T : Type*) [CommRing T] [Algebra B T] [Algebra R T]
    [IsScalarTower R B T] (M : Submonoid B) [IsLocalization M T]
    (d : Derivation R B B) (ω : Ω[B⁄R]) (h : d.liftKaehlerDifferential ω = 1) :
    Function.Injective fun t : T => t • KaehlerDifferential.map R R B T ω := by
  intro x y eq
  change x • KaehlerDifferential.map R R B T ω = y • KaehlerDifferential.map R R B T ω at eq
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj M (x-y)
  change (x-y) * algebraMap B T s.val = algebraMap B T a at hs
  have hz : KaehlerDifferential.map R R B T (a • ω) =
      KaehlerDifferential.map R R B T 0 := by
    rw [map_zero,map_smul,← algebraMap_smul T a,← hs,mul_comm,mul_smul,
      sub_smul,eq,sub_self,smul_zero]
  obtain ⟨b,hb⟩ := (IsLocalizedModule.eq_iff_exists M (KaehlerDifferential.map R R B T)).mp hz
  have ha : algebraMap B T a = algebraMap B T 0 := by
    apply (IsLocalization.eq_iff_exists M T).mpr
    refine ⟨b,?_⟩
    change b.val • (a • ω) = b.val • (0 : Ω[B⁄R]) at hb
    simpa only [map_smul,map_zero,h,smul_eq_mul,mul_one] using
      congrArg d.liftKaehlerDifferential hb
  rw [map_zero] at ha
  apply sub_eq_zero.mp
  apply (IsLocalization.map_units T s).mul_left_cancel
  rw [mul_zero,mul_comm,hs,ha]

end Q484.Crystal
