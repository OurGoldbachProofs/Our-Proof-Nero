import Q484.Crystal.TraceTransportPathReparamU

namespace Q484.Crystal
open Polynomial
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {N : ℕ} {I : Ideal A}
local notation "T" => AdjoinRoot (X^N : A[X])
local notation "ι" => algebraMap A T
local notation "S" => AdjoinRoot.root (X^N : A[X])

set_option maxHeartbeats 1600000 in
theorem trace_path_common_u (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (h : DividedPowers I) (pos : 0 < N) (hN : (N : A) = 0)
    (f g : W.CoordinateRing →ₐ[R] T) (s t u v : T →ₐ[A] A)
    (hs : s S = 0) (ht : t S ∈ I) (hu : u S = 0) (hv : v S ∈ I)
    (start : ∀ z, s (f z) = u (g z)) (finish : ∀ z, t (f z) = v (g z)) :
    ∃ (path : W.CoordinateRing →ₐ[R] T) (σ τ : T →ₐ[A] T),
      (σ.restrictScalars R).comp path = f ∧ (τ.restrictScalars R).comp path = g ∧
      s (σ S) = 0 ∧ u (τ S) = 0 ∧ t (σ S) ∈ I ∧ t (σ S) = v (τ S) := by
  let X₀ := AdjoinRoot.of W.polynomial X
  let Y₀ := AdjoinRoot.root W.polynomial
  let x := s (f X₀)
  let y := s (f Y₀)
  have base : (W.map (algebraMap R A)).Equation x y :=
    trace_transport_u_equation W ((s.restrictScalars R).comp f)
  obtain ⟨a,b,bez⟩ := smooth_partials_coprime (W.map (algebraMap R A)) base
  obtain ⟨P,_,_,_,hp⟩ := trace_transport_path_atlas_u W h pos hN
    (fun _ : Unit => x) (fun _ => y) (fun _ => a) (fun _ => b)
    (fun _ _ => by rw [sub_self]; exact I.zero_mem)
    (fun _ _ => by rw [sub_self]; exact I.zero_mem)
    (fun _ => base) (fun _ => bez)
  obtain ⟨p,pm,pn,px,py,_,pc⟩ := hp ()
  have hm : P.path () X₀-ι x ∈ Ideal.span {S} ∧ P.path () Y₀-ι y ∈ Ideal.span {S} := by
    simpa only [X₀,Y₀,px,py,add_sub_cancel_left] using And.intro pm pn
  have hc : ι b*(P.path () X₀-ι x)-ι a*(P.path () Y₀-ι y) = S := by
    simpa only [X₀,Y₀,px,py,add_sub_cancel_left] using pc
  obtain ⟨σ,hσ,eσ,mσ,zσ⟩ := trace_path_reparam_u W x y a b base bez
    (P.path ()) hm hc f s hs rfl rfl
  obtain ⟨τ,hτ,eτ,_,zτ⟩ := trace_path_reparam_u W x y a b base bez
    (P.path ()) hm hc g u hu (start X₀).symm (start Y₀).symm
  refine ⟨P.path (),σ,τ,hσ,hτ,zσ,zτ,trace_transport_path_mem t ht _ mσ,?_⟩
  rw [eσ,eτ]
  simp only [map_sub,map_mul,AlgHom.commutes,finish]

theorem trace_path_unique_u (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (h : DividedPowers I) (pos : 0 < N) (hN : (N : A) = 0)
    (f g : W.CoordinateRing →ₐ[R] T) (s t u v : T →ₐ[A] A)
    (hs : s S = 0) (ht : t S ∈ I) (hu : u S = 0) (hv : v S ∈ I)
    (start : ∀ z, s (f z) = u (g z)) (finish : ∀ z, t (f z) = v (g z)) :
    tracePathIntegral h pos hN f 0 (t S) = tracePathIntegral h pos hN g 0 (v S) := by
  obtain ⟨path,σ,τ,hσ,hτ,zσ,zτ,m,e⟩ :=
    trace_path_common_u W h pos hN f g s t u v hs ht hu hv start finish
  have left := trace_path_integral_change h pos hN path s t σ
    (by rw [hs]; exact I.zero_mem) ht (by rw [zσ]; exact I.zero_mem) m
  have right := trace_path_integral_change h pos hN path u v τ
    (by rw [hu]; exact I.zero_mem) hv (by rw [zτ]; exact I.zero_mem) (by rw [← e]; exact m)
  rw [hσ,hs,zσ,e] at left
  rw [hτ,hu,zτ] at right
  exact left.trans right.symm

end Q484.Crystal
