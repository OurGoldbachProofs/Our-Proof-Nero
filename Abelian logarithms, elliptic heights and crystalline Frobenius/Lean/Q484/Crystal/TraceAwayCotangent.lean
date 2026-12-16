import Q484.Crystal.TraceAwayGen
import Q484.Crystal.TraceAwaySurj
import Q484.Crystal.TraceInfinitySurj
import Q484.Crystal.TraceCotangentLinear
import Q484.Crystal.TraceLocalCotangent

namespace Q484.Crystal
open MvPolynomial
set_option maxHeartbeats 1500000
variable {k D : Type*} [Field k] [CommRing D] [Algebra k D]
    (η : D →ₐ[k] k) (s : D) (hs : η s ≠ 0)
    (A : Type*) [CommRing A] [Algebra k A] [Algebra D A] [IsScalarTower k D A]
    [IsLocalization.Away s A]

include hs in
theorem trace_clear_at_origin (r : D) (hr : algebraMap D A r = 0) :
    ∃ u : D, η u ≠ 0 ∧ u*r = 0 := by
  rw [← map_zero (algebraMap D A)] at hr
  obtain ⟨t,ht⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s) A).mp hr
  obtain ⟨n,hn⟩ := t.property
  change s^n = (t : D) at hn
  refine ⟨t,?_,ht.trans (mul_zero _)⟩
  rw [← hn,map_pow]
  exact pow_ne_zero n hs

include hs in
theorem trace_away_cotangent [Module.Finite k D]
    (E : WeierstrassCurve.Affine k) (φ : pdInfinityRing E →ₐ[k] A)
    (hφ : Function.Surjective φ)
    (o : A →+* k) (ho : ∀ r, o (algebraMap D A r) = η r)
    (ox : o (φ (AdjoinRoot.of (pdInfinityPolynomial E) Polynomial.X)) = 0)
    (oz : o (φ (AdjoinRoot.root (pdInfinityPolynomial E))) = 0)
    (F : MvPolynomial Bool k) (h0 : eval (fun _ => 0) F = 0)
    (hd : eval (fun _ => 0) (pderiv false F) ≠ 0)
    (hf : aeval (fun i : Bool => if i then φ (AdjoinRoot.root (pdInfinityPolynomial E))
      else φ (AdjoinRoot.of (pdInfinityPolynomial E) Polynomial.X)) F = 0) :
    RingHom.ker η = (RingHom.ker η)^2 := by
  obtain ⟨x,ex⟩ := trace_away_surj k s A (φ (AdjoinRoot.of (pdInfinityPolynomial E) Polynomial.X))
  obtain ⟨z,ez⟩ := trace_away_surj k s A (φ (AdjoinRoot.root (pdInfinityPolynomial E)))
  have hx : η x = 0 := by rw [← ho,ex,ox]
  have hz : η z = 0 := by rw [← ho,ez,oz]
  obtain ⟨gen,eq⟩ := trace_infinity_surj E φ hφ
  rw [← ex,← ez] at gen eq hf
  let g := IsScalarTower.toAlgHom k D A
  have ep : algebraMap D A (pdInfinityEq E x z) = 0 := by
    change g (pdInfinityEq E x z) = 0
    simpa only [pdInfinityEq,map_add,map_mul,map_sub,map_pow,g.commutes] using! eq
  have ev : g.comp (aeval (fun i : Bool => if i then z else x)) =
      aeval (fun i : Bool => if i then algebraMap D A z else algebraMap D A x) := by
    apply MvPolynomial.algHom_ext
    intro b
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    cases b <;> rfl
  have ef : algebraMap D A (aeval (fun i : Bool => if i then z else x) F) = 0 := by
    change (g.comp (aeval (fun i : Bool => if i then z else x))) F = 0
    rw [ev,hf]
  obtain ⟨u,hu,eq'⟩ := trace_clear_at_origin η s hs A _ ep
  obtain ⟨a,b,ha,lin⟩ := trace_cotangent_linear η x z hx hz F h0 hd
    (trace_clear_at_origin η s hs A _ ef)
  exact trace_local_cotangent E η x z hx hz u hu eq' a b ha lin
    (trace_away_gen η x z hx hz s hs A gen)

end Q484.Crystal
