import Q484.Crystal.TraceTransportTruncSmall
import Q484.Crystal.TraceTransportPathTriangleLocal
import Q484.Crystal.TraceTransportAtlasCover

namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {I : Ideal A} {N : ℕ} {J : Type*}

theorem TracePathAtlas.integral_small_param (P : TracePathAtlas R A B I N J)
    (h : DividedPowers I) (pos : 0 < N) (hN : (N : A) = 0) (i j : J)
    (ε : A) (he : ε ∈ I) (high : ∀ n : ℕ, 2 ≤ n → h.dpow n ε = 0)
    (param : P.ev i j (AdjoinRoot.root _) ∈ Ideal.span {ε}) (x y : B) :
    P.integral h pos hN i j (x • D R B y) = P.f i x * (P.f j y - P.f i y) := by
  have vanish (n : ℕ) (hn : 2 ≤ n) :
      h.dpow n (P.ev i j (AdjoinRoot.root _) - P.ev i i (AdjoinRoot.root _)) = 0 := by
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp param
    rw [P.zero,sub_zero,ha,mul_comm ε,h.dpow_mul he,high n hn,mul_zero]
  have e := trace_path_integral_small_between h pos hN (P.path i)
    (P.ev i i) (P.ev i j) (P.mem i i) (P.mem i j) vanish x y
  rw [P.zero,P.target,P.target,P.target] at e
  exact e

set_option maxHeartbeats 1800000 in
private theorem local_parameter (P : TracePathAtlas R A B I N J)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing B] [IsScalarTower R W.CoordinateRing B]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) B]
    (h : DividedPowers I) (pos : 0 < N) (hN : (N : A) = 0)
    (i j : J) (L : Ideal A) (diff : ∀ z, P.f j z - P.f i z ∈ L) :
    ∃ Q : TracePathAtlas R A B I N J, Q.f = P.f ∧ Q.ev i j (AdjoinRoot.root _) ∈ L := by
  have hd (r s : J) (z : B) : P.f r z - P.f s z ∈ I := by
    have e := trace_path_eval_diff (P.ev s s) (P.ev s r) (P.zero s) (P.mem s r) (P.path s z)
    rwa [P.target,P.target] at e
  let X₀ := AdjoinRoot.of W.polynomial X
  let Y₀ := AdjoinRoot.root W.polynomial
  let c := IsScalarTower.toAlgHom R W.CoordinateRing B
  let x := fun r => P.f r (c X₀)
  let y := fun r => P.f r (c Y₀)
  have base (r) : (W.map (algebraMap R A)).Equation (x r) (y r) :=
    trace_transport_u_equation W ((P.f r).comp c)
  choose a b bez using fun r => smooth_partials_coprime (W.map (algebraMap R A)) (base r)
  obtain ⟨Q,px,py,pe,_⟩ := trace_transport_path_atlas_u W h pos hN x y a b
    (fun r s => hd r s (c X₀)) (fun r s => hd r s (c Y₀)) base bez
  have eq (r) : Q.f r = (P.f r).comp c := trace_transport_u_ext W _ _ (px r) (py r)
  have unit (r) : IsUnit (Q.f r Y₀) := by
    rw [eq,AlgHom.comp_apply]
    exact (IsLocalization.map_units B (⟨Y₀,1,by simp⟩ : Submonoid.powers Y₀)).map (P.f r)
  refine ⟨Q.localize B Y₀ unit,?_,?_⟩
  · funext r
    apply IsLocalization.algHom_ext (Submonoid.powers Y₀)
    apply AlgHom.ext
    intro w
    change (Q.localize B Y₀ unit).f r (algebraMap W.CoordinateRing B w) =
      P.f r (algebraMap W.CoordinateRing B w)
    exact (Q.localize_f B Y₀ unit r w).trans (DFunLike.congr_fun (eq r) w)
  · change Q.ev i j (AdjoinRoot.root _) ∈ L
    rw [pe]
    exact L.sub_mem (L.mul_mem_left _ (diff (c X₀))) (L.mul_mem_left _ (diff (c Y₀)))

variable (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing B] [IsScalarTower R W.CoordinateRing B]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) B]

include W in
theorem TracePathAtlas.integral_small_local (P : TracePathAtlas R A B I N J)
    (h : DividedPowers I) (pos : 0 < N) (hN : (N : A) = 0) (i j : J)
    (ε : A) (he : ε ∈ I) (high : ∀ n : ℕ, 2 ≤ n → h.dpow n ε = 0)
    (diff : ∀ z, P.f j z - P.f i z ∈ Ideal.span {ε}) (x y : B) :
    P.integral h pos hN i j (x • D R B y) = P.f i x * (P.f j y - P.f i y) := by
  obtain ⟨Q,eq,param⟩ := local_parameter P W h pos hN i j _ diff
  have e : P.integral h pos hN i j = Q.integral h pos hN i j :=
    trace_path_unique_local W B h pos hN (P.path i) (Q.path i)
      (P.ev i i) (P.ev i j) (Q.ev i i) (Q.ev i j) (P.zero i) (P.mem i j)
      (Q.zero i) (Q.mem i j) (fun z => by rw [P.target,Q.target,eq])
      (fun z => by rw [P.target,Q.target,eq])
  rw [e,Q.integral_small_param h pos hN i j ε he high param,eq]

variable {E : PrimitiveSystem R B A J} {h : DividedPowers I} {pos : 0 < N}
    {hN : (N : A) = 0} (Q : TraceChartSystem E I h pos hN)

include W Q in
theorem TraceChartSystem.integral_small_local (i j : J)
    (ε : A) (he : ε ∈ I) (high : ∀ n : ℕ, 2 ≤ n → h.dpow n ε = 0)
    (diff : ∀ z, E.f j z - E.f i z ∈ Ideal.span {ε}) (x y : B) :
    E.integral i j (x • D R B y) = E.f i x * (E.f j y - E.f i y) := by
  rw [Q.ei,Q.ef]
  rw [Q.ef] at diff
  exact Q.atlas.integral_small_local W h pos hN i j ε he high diff x y

include W Q in
theorem TraceChartSystem.integral_small_base (i j : J)
    {D₀ : Ideal R} (g : DividedPowers D₀) (pd : g.IsDPMorphism h (algebraMap R A))
    (ε : R) (he : ε ∈ D₀) (high : ∀ n : ℕ, 2 ≤ n → g.dpow n ε = 0)
    (diff : ∀ z, E.f j z - E.f i z ∈ Ideal.span {algebraMap R A ε}) (x y : B) :
    E.integral i j (x • D R B y) = E.f i x * (E.f j y - E.f i y) := by
  apply Q.integral_small_local W i j (algebraMap R A ε)
    (pd.1 (Ideal.mem_map_of_mem _ he)) _ diff x y
  intro n hn
  rw [← pd.map_dpow he,high n hn,map_zero]

end Q484.Crystal

