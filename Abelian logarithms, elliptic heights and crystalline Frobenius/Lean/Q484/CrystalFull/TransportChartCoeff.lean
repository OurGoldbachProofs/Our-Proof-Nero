import Q484.CrystalFull.TransportCanonicalGenerator

namespace Q484.Crystal
open WeierstrassCurve KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W
local notation "l" => KaehlerDifferential.map R R U T
local notation "r" => KaehlerDifferential.map R R V T
set_option maxHeartbeats 5000000

theorem transport_chart_coeff (δ : Derivation R T T)
    (span : ∀ t, δ t • l (traceTransportBasis W).ω.val.1.1 = D R T t) :
    δ.liftKaehlerDifferential (l (traceTransportBasis W).ω.val.1.1) = 1 ∧
    (∀ m : KaehlerDifferential R U, ∃ c : U,
      δ.liftKaehlerDifferential (l m) = algebraMap U T c) ∧
    (∀ m : KaehlerDifferential R V, ∃ c : V,
      δ.liftKaehlerDifferential (r m) = algebraMap V T c) := by
  obtain ⟨d,ω,v,canonical,left,right,glue,hn,_⟩ := transport_curve_canonical_generator W
  subst ω
  have eq : δ = d := by
    ext x
    have e := congrArg d.liftKaehlerDifferential (span x)
    rw [map_smul,hn,smul_eq_mul,mul_one,d.liftKaehlerDifferential_comp_D] at e
    exact e
  subst δ
  refine ⟨hn,?_,?_⟩
  · intro m
    obtain ⟨b,rfl⟩ := left m
    refine ⟨b,?_⟩
    rw [map_smul l,← algebraMap_smul T,map_smul,hn,smul_eq_mul,mul_one]
  · intro m
    obtain ⟨b,rfl⟩ := right m
    refine ⟨b,?_⟩
    rw [map_smul r,← algebraMap_smul T,← glue,map_smul,hn,smul_eq_mul,mul_one]

end Q484.Crystal
