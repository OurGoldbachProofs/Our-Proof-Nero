import Q484.Crystal.TraceTransportUUnique
import Q484.Crystal.TraceTransportAtlasExtension
import Q484.Crystal.TraceTransportAtlasDiff

namespace Q484.Crystal
open Polynomial WeierstrassCurve
universe u
variable {R T U S : Type u} [CommRing R] [CommRing T] [CommRing U] [CommRing S]
    [Algebra R T] [Algebra R U] [Algebra R S] [Algebra U S] [IsScalarTower R U S]
    {L J : Type*} {N : ℕ} (W : WeierstrassCurve.Affine R)
    [Algebra W.CoordinateRing T] [IsScalarTower R W.CoordinateRing T]
    {E : PrimitiveSystem R W.CoordinateRing U L} {F : PrimitiveSystem R T S J}
    {I : Ideal U} {K : Ideal S} {h : DividedPowers I} {k : DividedPowers K}
    {pos : 0 < N} {hN : (N : U) = 0} {hN' : (N : S) = 0}

local notation "xx" => AdjoinRoot.of W.polynomial X
local notation "yy" => AdjoinRoot.root W.polynomial
local notation "ι" => algebraMap U (AdjoinRoot (X^N : U[X]))
local notation "κ" => algebraMap S (AdjoinRoot (X^N : S[X]))
local notation "s₀" => AdjoinRoot.root (X^N : S[X])

set_option maxHeartbeats 2200000 in
theorem trace_chart_square_u
    (P : TraceChartSystem E I h pos hN) (Q : TraceChartSystem F K k pos hN')
    (l : L → J) (pd : h.IsDPMorphism k (algebraMap U S)) (a b : L → U)
    (bez : ∀ i, let V := W.map (algebraMap R U)
                let x := P.atlas.f i xx
                let y := P.atlas.f i yy
                a i*(V.a₁*y-(3*x^2+2*V.a₂*x+V.a₄))+b i*(2*y+V.a₁*x+V.a₃) = 1)
    (coord : ∀ i, ι (b i)*(P.atlas.path i xx-ι (P.atlas.f i xx))-
      ι (a i)*(P.atlas.path i yy-ι (P.atlas.f i yy)) = AdjoinRoot.root _)
    (points : ∀ i,
      Q.atlas.f (l i) (algebraMap W.CoordinateRing T xx) = algebraMap U S (P.atlas.f i xx) ∧
      Q.atlas.f (l i) (algebraMap W.CoordinateRing T yy) = algebraMap U S (P.atlas.f i yy)) :
    Nonempty (TraceChartSquare P Q l) := by
  let f := IsScalarTower.toAlgHom R U S
  let q := fun i => (Q.atlas.path (l i)).comp (IsScalarTower.toAlgHom R W.CoordinateRing T)
  let d := fun i z => q i z - κ (f (P.atlas.f i z))
  have md (i : L) (z : W.CoordinateRing)
      (hz : Q.atlas.f (l i) (algebraMap W.CoordinateRing T z) = algebraMap U S (P.atlas.f i z)) :
      d i z ∈ Ideal.span {s₀} := by
    have e := trace_atlas_diff Q.atlas (l i) (algebraMap W.CoordinateRing T z)
    rw [hz] at e
    exact e
  let t := fun i => κ (f (b i))*d i xx - κ (f (a i))*d i yy
  have mt (i : L) : t i ∈ Ideal.span {s₀} := by
    let M := Ideal.span {s₀}
    exact M.sub_mem (M.mul_mem_left _ (md i xx (points i).1))
      (M.mul_mem_left _ (md i yy (points i).2))
  let σ := fun i => traceTruncSubst N (t i) (trace_trunc_pow_of_mem N _ (mt i))
  refine trace_chart_square_of_plane P Q l pd xx yy a b coord points σ ?_
  intro i
  have root : σ i s₀ = t i := trace_trunc_subst_root N _ _
  let g := ((σ i).restrictScalars R).comp (traceTruncBase N f)
  have gc (u : U) : g (ι u) = κ (f u) := by
    change σ i (traceTruncBase N f (ι u)) = _
    rw [trace_trunc_base_c,AlgHom.commutes]
  have gs : g (AdjoinRoot.root (X^N : U[X])) = t i := by
    change σ i (traceTruncBase N f (AdjoinRoot.root _)) = _
    rw [trace_trunc_base_x,root]
  have mem (z : W.CoordinateRing) :
      g (P.atlas.path i z) - κ (f (P.atlas.f i z)) ∈ Ideal.span {s₀} := by
    rw [← gc,← map_sub]
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (trace_atlas_diff P.atlas i z)
    rw [hw,map_mul,gs]
    exact (Ideal.span {s₀}).mul_mem_right _ (mt i)
  have base := trace_transport_u_map W f _ _ (trace_transport_u_equation W (P.atlas.f i))
  have hb := trace_transport_u_bez_map W f _ _ (a i) (b i) (bez i)
  change q i = g.comp (P.atlas.path i)
  refine trace_transport_u_unique W _ _ _ _ base hb (t i) (mt i) _ _
    ⟨md i xx (points i).1,md i yy (points i).2,rfl⟩ ⟨mem xx,mem yy,?_⟩
  simpa only [AlgHom.comp_apply,map_sub,map_mul,gc,gs] using congrArg g (coord i)

end Q484.Crystal
