import Q484.Crystal.TraceTransportPathUniqueLocal
import Q484.Crystal.TraceTransportAtlasLocalize
import Q484.Crystal.TraceTransportPathAtlasU
import Q484.Crystal.TraceTransportUUnique
import Q484.Crystal.KahlerSmooth

namespace Q484.Crystal
open Polynomial

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {I : Ideal A} {N : ℕ}
local notation "T" => AdjoinRoot (X^N : A[X])

theorem trace_path_eval_diff (s t : T →ₐ[A] A)
    (hs : s (AdjoinRoot.root _) = 0) (ht : t (AdjoinRoot.root _) ∈ I)
    (w : T) : t w-s w ∈ I := by
  let q := Ideal.Quotient.mkₐ A I
  have e : q.comp t = q.comp s := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply,AlgHom.comp_apply,hs,map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,sub_eq_zero]
  exact DFunLike.congr_fun e w

set_option maxHeartbeats 1200000 in
theorem trace_path_local_atlas (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (C : Type*) [CommRing C] [Algebra R C] [Algebra W.CoordinateRing C]
    [IsScalarTower R W.CoordinateRing C] [IsLocalization.Away (AdjoinRoot.root W.polynomial) C]
    (h : DividedPowers I) (pos : 0 < N) (hN : (N : A) = 0)
    {J : Type*} (F : J → C →ₐ[R] A) (hd : ∀ i j w, F i w-F j w ∈ I) :
    ∃ P : TracePathAtlas R A C I N J, P.f = F := by
  let X₀ := AdjoinRoot.of W.polynomial X
  let Y₀ := AdjoinRoot.root W.polynomial
  let c := IsScalarTower.toAlgHom R W.CoordinateRing C
  let x := fun i => F i (c X₀)
  let y := fun i => F i (c Y₀)
  have base (i) : (W.map (algebraMap R A)).Equation (x i) (y i) :=
    trace_transport_u_equation W ((F i).comp c)
  choose a b bez using fun i => smooth_partials_coprime (W.map (algebraMap R A)) (base i)
  obtain ⟨P,px,py,_,_⟩ := trace_transport_path_atlas_u W h pos hN x y a b
    (fun i j => hd i j (c X₀)) (fun i j => hd i j (c Y₀)) base bez
  have eq (i) : P.f i = (F i).comp c := trace_transport_u_ext W _ _ (px i) (py i)
  have unit (i) : IsUnit (P.f i Y₀) := by
    rw [eq,AlgHom.comp_apply]
    exact (IsLocalization.map_units C (⟨Y₀,1,by simp⟩ : Submonoid.powers Y₀)).map (F i)
  refine ⟨P.localize C Y₀ unit,?_⟩
  funext i
  apply IsLocalization.algHom_ext (Submonoid.powers Y₀)
  apply AlgHom.ext
  intro w
  change (P.localize C Y₀ unit).f i (algebraMap W.CoordinateRing C w) =
    F i (algebraMap W.CoordinateRing C w)
  exact (P.localize_f C Y₀ unit i w).trans (DFunLike.congr_fun (eq i) w)

set_option maxHeartbeats 1500000 in
theorem trace_path_triangle_local (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (C : Type*) [CommRing C] [Algebra R C] [Algebra W.CoordinateRing C]
    [IsScalarTower R W.CoordinateRing C] [IsLocalization.Away (AdjoinRoot.root W.polynomial) C]
    (h : DividedPowers I) (pos : 0 < N) (hN : (N : A) = 0)
    (f g r : C →ₐ[R] T) (s t u v p q : T →ₐ[A] A)
    (hs : s (AdjoinRoot.root _) = 0) (ht : t (AdjoinRoot.root _) ∈ I)
    (hu : u (AdjoinRoot.root _) = 0) (hv : v (AdjoinRoot.root _) ∈ I)
    (hp : p (AdjoinRoot.root _) = 0) (hq : q (AdjoinRoot.root _) ∈ I)
    (first : ∀ z, s (f z) = p (r z)) (mid : ∀ z, t (f z) = u (g z))
    (last : ∀ z, v (g z) = q (r z)) :
    tracePathIntegral h pos hN f 0 (t (AdjoinRoot.root _)) +
      tracePathIntegral h pos hN g 0 (v (AdjoinRoot.root _)) =
      tracePathIntegral h pos hN r 0 (q (AdjoinRoot.root _)) := by
  let J := {e : C →ₐ[R] A // ∀ w, e w - s (f w) ∈ I}
  let i : J := ⟨(s.restrictScalars R).comp f,fun w => by
    change s (f w)-s (f w) ∈ I
    rw [sub_self]
    exact I.zero_mem⟩
  let j : J := ⟨(t.restrictScalars R).comp f,fun w => trace_path_eval_diff s t hs ht (f w)⟩
  let k : J := ⟨(q.restrictScalars R).comp r,fun w => by
    rw [first]
    exact trace_path_eval_diff p q hp hq (r w)⟩
  have hd (a b : J) (w : C) : a.val w-b.val w ∈ I := by
    simpa only [sub_sub_sub_cancel_right] using I.sub_mem (a.property w) (b.property w)
  obtain ⟨P,hP⟩ := trace_path_local_atlas W C h pos hN (fun a : J => a.val) hd
  have target (a b : J) (w : C) : P.ev a b (P.path a w) = b.val w := by
    rw [P.target,hP]
  have ef := trace_path_unique_local W C h pos hN f (P.path i) s t (P.ev i i) (P.ev i j)
    hs ht (P.zero i) (P.mem i j) (fun w => (target i i w).symm) (fun w => (target i j w).symm)
  have eg := trace_path_unique_local W C h pos hN g (P.path j) u v (P.ev j j) (P.ev j k)
    hu hv (P.zero j) (P.mem j k) (fun w => (mid w).symm.trans (target j j w).symm)
      (fun w => (last w).trans (target j k w).symm)
  have er := trace_path_unique_local W C h pos hN r (P.path i) p q (P.ev i i) (P.ev i k)
    hp hq (P.zero i) (P.mem i k) (fun w => (first w).symm.trans (target i i w).symm)
      (fun w => (target i k w).symm)
  rw [ef,eg,er]
  exact (P.integral_triangle h pos hN i j k).symm

end Q484.Crystal

