import Q484.Crystal.TraceTransportPathLength
import Q484.Crystal.TraceTransportScalarLocalForms

namespace Q484.Crystal
open Polynomial KaehlerDifferential
variable {R A A' : Type*} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R A'] {N M : ℕ} {I : Ideal A} {I' : Ideal A'}

set_option maxHeartbeats 1500000 in
theorem trace_path_unique_local_length (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (C : Type*) [CommRing C] [Algebra R C] [Algebra W.CoordinateRing C]
    [IsScalarTower R W.CoordinateRing C] [IsLocalization.Away (AdjoinRoot.root W.polynomial) C]
    (h : DividedPowers I) (pm : 0 < M) (pn : 0 < N) (hm : (M : A) = 0) (hn : (N : A) = 0)
    (f : C →ₐ[R] AdjoinRoot (X^M : A[X])) (g : C →ₐ[R] AdjoinRoot (X^N : A[X]))
    (s t : AdjoinRoot (X^M : A[X]) →ₐ[A] A) (u v : AdjoinRoot (X^N : A[X]) →ₐ[A] A)
    (hs : s (AdjoinRoot.root _) = 0) (ht : t (AdjoinRoot.root _) ∈ I)
    (hu : u (AdjoinRoot.root _) = 0) (hv : v (AdjoinRoot.root _) ∈ I)
    (start : ∀ z, s (f z) = u (g z)) (finish : ∀ z, t (f z) = v (g z)) :
    tracePathIntegral h pm hm f 0 (t (AdjoinRoot.root _)) =
    tracePathIntegral h pn hn g 0 (v (AdjoinRoot.root _)) := by
  have p : 0 < min M N := lt_min pm pn
  have hz : ((min M N : ℕ) : A) = 0 := by
    rcases le_total M N with e | e
    · rwa [min_eq_left e]
    · rwa [min_eq_right e]
  have l := min_le_left M N
  have r := min_le_right M N
  obtain ⟨a,ha,ea⟩ := trace_trunc_project_endpoint h l p hz s (hs.symm ▸ I.zero_mem)
  obtain ⟨b,hb,eb⟩ := trace_trunc_project_endpoint h l p hz t ht
  obtain ⟨c,hc,ec⟩ := trace_trunc_project_endpoint h r p hz u (hu.symm ▸ I.zero_mem)
  obtain ⟨d,hd,ed⟩ := trace_trunc_project_endpoint h r p hz v hv
  have e := trace_path_unique_local W C h p hz
    (((traceTruncProject A l).restrictScalars R).comp f)
    (((traceTruncProject A r).restrictScalars R).comp g) a b c d
    (ha.trans hs) (hb.symm ▸ ht) (hc.trans hu) (hd.symm ▸ hv)
    (fun z => (ea (f z)).trans ((start z).trans (ec (g z)).symm))
    (fun z => (eb (f z)).trans ((finish z).trans (ed (g z)).symm))
  rw [hb,hd] at e
  apply LinearMap.ext
  intro w
  rw [← trace_path_integral_project_all h l p hz hm 0 _ f w,
    ← trace_path_integral_project_all h r p hz hn 0 _ g w,e]

variable {R' C' : Type*} [CommRing R'] [CommRing C']
    [Algebra R R'] [Algebra R' A'] [IsScalarTower R R' A']
    [Algebra R C'] [Algebra R' C'] [IsScalarTower R R' C']

set_option maxHeartbeats 1400000 in
theorem trace_path_scalar_local_length (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (C : Type*) [CommRing C] [Algebra R C] [Algebra W.CoordinateRing C]
    [IsScalarTower R W.CoordinateRing C] [IsLocalization.Away (AdjoinRoot.root W.polynomial) C]
    (h : DividedPowers I) (k : DividedPowers I') (pm : 0 < M) (pn : 0 < N)
    (hm : (M : A) = 0) (hn : (N : A') = 0)
    (F : A →ₐ[R] A') (hF : h.IsDPMorphism k F.toRingHom)
    (f : C →ₐ[R] C') (u : C →ₐ[R] AdjoinRoot (X^M : A[X]))
    (v : C' →ₐ[R'] AdjoinRoot (X^N : A'[X]))
    (s t : AdjoinRoot (X^M : A[X]) →ₐ[A] A) (s' t' : AdjoinRoot (X^N : A'[X]) →ₐ[A'] A')
    (hs : s (AdjoinRoot.root _) = 0) (ht : t (AdjoinRoot.root _) ∈ I)
    (hs' : s' (AdjoinRoot.root _) = 0) (ht' : t' (AdjoinRoot.root _) ∈ I')
    (start : ∀ z, F (s (u z)) = s' (v (f z)))
    (finish : ∀ z, F (t (u z)) = t' (v (f z))) (x y : C) :
    tracePathIntegral k pn hn v 0 (t' (AdjoinRoot.root _)) (f x • D R' C' (f y)) =
      F (tracePathIntegral h pm hm u 0 (t (AdjoinRoot.root _)) (x • D R C y)) := by
  have hm' : (M : A') = 0 := by simpa only [map_natCast,map_zero] using congrArg F hm
  obtain ⟨e,he,es⟩ := trace_path_scalar_eval F s
  obtain ⟨d,hd,dt⟩ := trace_path_scalar_eval F t
  have h₀ : e (AdjoinRoot.root _) = 0 := by rw [he,hs,map_zero]
  have h₁ : d (AdjoinRoot.root _) ∈ I' := by
    rw [hd]
    exact hF.1 (Ideal.mem_map_of_mem _ ht)
  have eq := trace_path_unique_local_length W C k pm pn hm' hn ((traceTruncBase M F).comp u)
    ((v.restrictScalars R).comp f) e d s' t' h₀ h₁ hs' ht'
    (fun z => (es (u z)).trans (start z)) (fun z => (dt (u z)).trans (finish z))
  rw [hd] at eq
  rw [trace_path_integral_base h k pm hm hm' F (traceTruncBase M F) hF
    (trace_trunc_base_c M F) (trace_trunc_base_x M F) I.zero_mem ht,
    map_zero,eq,trace_path_integral_scalar_pair]

theorem trace_path_scalar_local_length_forms (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (C : Type*) [CommRing C] [Algebra R C] [Algebra W.CoordinateRing C]
    [IsScalarTower R W.CoordinateRing C] [IsLocalization.Away (AdjoinRoot.root W.polynomial) C]
    (h : DividedPowers I) (k : DividedPowers I') (pm : 0 < M) (pn : 0 < N)
    (hm : (M : A) = 0) (hn : (N : A') = 0)
    [Algebra C C'] [IsScalarTower R C C'] (F : A →ₐ[R] A') (hF : h.IsDPMorphism k F.toRingHom)
    (u : C →ₐ[R] AdjoinRoot (X^M : A[X])) (v : C' →ₐ[R'] AdjoinRoot (X^N : A'[X]))
    (s t : AdjoinRoot (X^M : A[X]) →ₐ[A] A) (s' t' : AdjoinRoot (X^N : A'[X]) →ₐ[A'] A')
    (hs : s (AdjoinRoot.root _) = 0) (ht : t (AdjoinRoot.root _) ∈ I)
    (hs' : s' (AdjoinRoot.root _) = 0) (ht' : t' (AdjoinRoot.root _) ∈ I')
    (start : ∀ z, F (s (u z)) = s' (v (algebraMap C C' z)))
    (finish : ∀ z, F (t (u z)) = t' (v (algebraMap C C' z))) (w : Ω[C⁄R]) :
    tracePathIntegral k pn hn v 0 (t' (AdjoinRoot.root _))
      (KaehlerDifferential.map R R' C C' w) =
    F (tracePathIntegral h pm hm u 0 (t (AdjoinRoot.root _)) w) :=
  trace_scalar_of_pair F (tracePathIntegral h pm hm u 0 (t (AdjoinRoot.root _)))
    (tracePathIntegral k pn hn v 0 (t' (AdjoinRoot.root _)))
    (trace_path_scalar_local_length W C h k pm pn hm hn F hF (IsScalarTower.toAlgHom R C C')
      u v s t s' t' hs ht hs' ht' start finish) w

end Q484.Crystal
