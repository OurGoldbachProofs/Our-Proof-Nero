import Q484.Crystal.TraceTransportPathUniqueU
import Q484.Crystal.TraceTransportTruncEval
import Q484.Crystal.TraceTransportTruncPath

namespace Q484.Crystal
open Polynomial
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {I : Ideal A} {N : ℕ}
local notation "T" => AdjoinRoot (X^N : A[X])

/-- Every substitution acts as the identity modulo the nilradical. -/
theorem trace_path_subst_isUnit (σ : T →ₐ[A] T) (x : T) (hx : IsUnit (σ x)) :
    IsUnit x := by
  let q := Ideal.Quotient.mkₐ A (nilradical T)
  have eq : q.comp σ = q := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply]
    have h : ∀ z : T, z^N = 0 → q z = 0 := fun z hz =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ⟨N,hz⟩)
    have hz : σ (AdjoinRoot.root (X^N : A[X])) ^ N = 0 := by
      rw [← map_pow, trace_trunc_root_pow, map_zero]
    exact (h _ hz).trans (h _ (trace_trunc_root_pow A N)).symm
  have hn : IsNilpotent (x - σ x) := by
    apply mem_nilradical.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (x - σ x) = 0
    rw [map_sub, show q (σ x) = q x from DFunLike.congr_fun eq x, sub_self]
  have hu := hn.isUnit_add_left_of_commute hx (Commute.all _ _)
  rwa [add_comm, sub_add_cancel] at hu

set_option maxHeartbeats 1200000 in
theorem trace_path_unique_local (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (C : Type*) [CommRing C] [Algebra R C] [Algebra W.CoordinateRing C]
    [IsScalarTower R W.CoordinateRing C] [IsLocalization.Away (AdjoinRoot.root W.polynomial) C]
    (h : DividedPowers I) (pos : 0 < N) (hN : (N : A) = 0)
    (f g : C →ₐ[R] T) (s t u v : T →ₐ[A] A)
    (hs : s (AdjoinRoot.root _) = 0) (ht : t (AdjoinRoot.root _) ∈ I)
    (hu : u (AdjoinRoot.root _) = 0) (hv : v (AdjoinRoot.root _) ∈ I)
    (start : ∀ z, s (f z) = u (g z)) (finish : ∀ z, t (f z) = v (g z)) :
    tracePathIntegral h pos hN f 0 (t (AdjoinRoot.root _)) =
    tracePathIntegral h pos hN g 0 (v (AdjoinRoot.root _)) := by
  let i := Algebra.algHom R W.CoordinateRing C
  let y := AdjoinRoot.root W.polynomial
  obtain ⟨path,σ,τ,ef,eg,zs,zu,mt,tv⟩ := trace_path_common_u W h pos hN
    (f.comp i) (g.comp i) s t u v hs ht hu hv (fun b => start (i b)) (fun b => finish (i b))
  have hy : IsUnit (i y) :=
    IsLocalization.map_units C (⟨y,1,by simp⟩ : Submonoid.powers y)
  have hp : IsUnit (path y) := by
    apply trace_path_subst_isUnit σ
    rw [show σ (path y) = f (i y) from DFunLike.congr_fun ef y]
    exact hy.map f
  let p : C →ₐ[R] T := IsLocalization.Away.liftAlgHom y hp
  have pi : p.comp i = path := by
    apply AlgHom.ext
    intro b
    change p (algebraMap W.CoordinateRing C b) = path b
    simp [p]
  have lift (α : T →ₐ[A] T) (a : C →ₐ[R] T)
      (ha : (α.restrictScalars R).comp path = a.comp i) :
      (α.restrictScalars R).comp p = a := by
    apply IsLocalization.algHom_ext (Submonoid.powers y)
    change ((α.restrictScalars R).comp p).comp i = a.comp i
    change (α.restrictScalars R).comp (p.comp i) = a.comp i
    rw [pi, ha]
  have e := trace_path_integral_change h pos hN p s t σ
    (by rw [hs]; exact I.zero_mem) ht (by rw [zs]; exact I.zero_mem) mt
  have e' := trace_path_integral_change h pos hN p u v τ
    (by rw [hu]; exact I.zero_mem) hv (by rw [zu]; exact I.zero_mem) (tv ▸ mt)
  rw [lift σ f ef,hs,zs,tv] at e
  rw [lift τ g eg,hu,zu] at e'
  exact e.trans e'.symm

end Q484.Crystal
