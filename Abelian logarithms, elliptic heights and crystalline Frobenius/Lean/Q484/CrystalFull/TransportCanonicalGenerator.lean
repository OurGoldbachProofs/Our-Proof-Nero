import Q484.CrystalFull.TransportDerivation
import Q484.CrystalFull.TransportDlog

namespace Q484.Crystal
open WeierstrassCurve KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W
set_option maxHeartbeats 5000000

private theorem transport_generator_unique {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {a b : A} (cop : IsCoprime a b) {w v : M}
    (h : b • w = b • v) (g : (-a) • w = (-a) • v) : w = v := by
  obtain ⟨r,s,e⟩ := cop
  rw [neg_smul,neg_smul,neg_inj] at g
  calc
    w = (r*a+s*b) • w := by rw [e,one_smul]
    _ = (r*a+s*b) • v := by rw [add_smul,add_smul,mul_smul,mul_smul,g,h,mul_smul,mul_smul]
    _ = v := by rw [e,one_smul]

theorem transport_curve_canonical_generator :
    ∃ (δ : Derivation R T T) (ω : KaehlerDifferential R U) (v : KaehlerDifferential R V),
      ω = (traceTransportBasis W).ω.val.1.1 ∧
      Function.Surjective (fun b : U => b • ω) ∧
      Function.Surjective (fun c : V => c • v) ∧
      KaehlerDifferential.map R R U T ω = KaehlerDifferential.map R R V T v ∧
      δ.liftKaehlerDifferential (KaehlerDifferential.map R R U T ω) = 1 ∧
      (∀ t, δ t • KaehlerDifferential.map R R U T ω = D R T t) ∧
      (∀ t, (traceTransportBasis W).transportResidue (δ t) = 0) ∧
      (traceTransportBasis W).transportResidue (pdInfZ W T * δ (pdLocY W T)) = -3 ∧
      δ (traceTransportBasis W).η.val.2 =
        algebraMap U T (-traceFrobX W) -
        algebraMap V T (traceEtaCoeff (W.map (algebraMap R V)) (traceFrobT W) (traceFrobZ W)) := by
  obtain ⟨ω,d,dx,dy,he,hbij⟩ := trace_basis_u_differential_deriv W
  obtain ⟨v,dt,dz,hv⟩ := trace_basis_v_differential W
  obtain ⟨ct,cz⟩ := trace_transport_overlap_coordinates W
  have reg := trace_transport_basis_glue W T ω v ct cz dx dy dt dz
  have hu : Function.Surjective (fun b : U => b • ω) := by
    intro a
    refine ⟨d.liftKaehlerDifferential a,hbij.1 ?_⟩
    rw [map_smul,he,smul_eq_mul,mul_one]
  obtain ⟨δ,hδ,left,right⟩ := transport_overlap_derivation
    (Submonoid.powers (traceFrobY W)) ω v d he hu hv.2 reg
  obtain ⟨dx₀,dy₀,_,_,eta⟩ :=
    Classical.choose_spec (trace_transport_long_basis W (trace_transport_curve_gap W))
  have h : (traceTransportBasis W).η.val.2 = -((pdLocX W T)^2 * pdInfZ W T) :=
    congrArg Prod.snd eta
  have closed := trace_transport_basis_eta_closed W ω v dx dy reg
  have eq : δ (traceTransportBasis W).η.val.2 =
        algebraMap U T (-traceFrobX W) -
        algebraMap V T (traceEtaCoeff (W.map (algebraMap R V)) (traceFrobT W) (traceFrobZ W)) := by
    apply trace_basis_overlap T (Submonoid.powers (traceFrobY W)) d ω he
    dsimp only
    rw [hδ,h,← closed,map_smul,map_smul,sub_smul,algebraMap_smul,algebraMap_smul,reg]
  let w := KaehlerDifferential.map R R U T ω
  have hn : δ.liftKaehlerDifferential w = 1 := by
    apply trace_basis_overlap T (Submonoid.powers (traceFrobY W)) d ω he
    change δ.liftKaehlerDifferential w • w = (1:T) • w
    rw [one_smul]
    refine kahler_add_ext (((LinearMap.toSpanSingleton T (KaehlerDifferential R T) w).comp
      δ.liftKaehlerDifferential).restrictScalars R) LinearMap.id ?_ w
    intro x y
    change δ.liftKaehlerDifferential (x • D R T y) • w = x • D R T y
    rw [map_smul,δ.liftKaehlerDifferential_comp_D,smul_eq_mul,mul_smul]
    exact congrArg (x • ·) (hδ y)
  have canonical : ω = (traceTransportBasis W).ω.val.1.1 := by
    apply transport_generator_unique (smooth_partials_coprime _ (trace_transport_frob_basis_affine W))
    · exact dx.symm.trans dx₀
    · rw [neg_sub]
      exact dy.symm.trans dy₀
  refine ⟨δ,ω,v,canonical,hu,hv.2,reg,hn,hδ,(traceTransportBasis W).transport_exact δ left right ⟨_,_,eq⟩,?_,eq⟩
  have hy : δ (pdLocY W T) = 3*(pdLocX W T)^2+2*algebraMap R T W.a₂*(pdLocX W T)+
        algebraMap R T W.a₄-algebraMap R T W.a₁*(pdLocY W T) := by
    apply trace_basis_overlap T (Submonoid.powers (traceFrobY W)) d ω he
    dsimp only
    rw [hδ]
    have hy := congrArg (KaehlerDifferential.map R R U T) dy
    rw [KaehlerDifferential.map_D,map_smul,← algebraMap_smul T] at hy
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,← IsScalarTower.algebraMap_apply R U T] at hy
    exact hy
  rw [hy]
  exact transport_dlog_y W

end Q484.Crystal






