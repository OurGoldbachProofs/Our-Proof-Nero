import Q484.Projection.LocalizedClear
import Q484.Arch.TraceSpecialization

namespace Q484.Projection
open MvPolynomial Q484.Arch

set_option maxHeartbeats 600000
private theorem adjugate_sum_map {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (m : R →+* S) (A : Matrix ι ι R) (v : ι → R) (i : ι) :
    (∑ j, (m.mapMatrix A).adjugate i j * m (v j)) =
      m (∑ j, A.adjugate i j * v j) := by
  rw [map_sum m]
  apply Finset.sum_congr rfl
  intro j _
  have ha : m (A.adjugate i j) = (m.mapMatrix A).adjugate i j := by
    change m.mapMatrix A.adjugate i j = _
    rw [RingHom.map_adjugate]
  rw [map_mul m, ha]

variable {ι σ F B K L : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Algebra F ℂ] [CommRing B] [IsDomain B] [Algebra F B]
    [Algebra (MvPolynomial σ F) B] [IsScalarTower F (MvPolynomial σ F) B]
    [Field K] [Field L] [Algebra K L] [Module.Finite K L] [Algebra.IsSeparable K L]
    [Algebra (MvPolynomial σ F) K] [Algebra B L] [IsFractionRing B L]
    [Algebra (MvPolynomial σ F) L] [IsScalarTower (MvPolynomial σ F) B L]
    [IsScalarTower (MvPolynomial σ F) K L]

theorem localized_trace_eval_field (b : Module.Basis ι K L) (basis : ι → B)
    (hb : ∀ i, algebraMap B L (basis i) = b i) (s : B)
    (A : Matrix ι ι (MvPolynomial σ F)) (v : ι → MvPolynomial σ F)
    (hA : (algebraMap (MvPolynomial σ F) K).mapMatrix A = Algebra.traceMatrix K b)
    (hv : ∀ i, algebraMap (MvPolynomial σ F) K (v i) =
      Algebra.trace K L (b i * algebraMap B L s))
    (ev : B →ₐ[F] ℂ) (hne : ev (algebraMap (MvPolynomial σ F) B A.det) ≠ 0) :
    eval (Sum.elim (fun i => ev (algebraMap (MvPolynomial σ F) B (X i)))
      (Sum.elim (fun i => ev (basis i))
        (fun _ => (ev (algebraMap (MvPolynomial σ F) B A.det))⁻¹)))
      (traceChart ((MvPolynomial.map (algebraMap F ℂ)).mapMatrix A)
        (fun i => MvPolynomial.map (algebraMap F ℂ) (v i))) = ev s := by
  let r := algebraMap (MvPolynomial σ F) B

  let m : MvPolynomial σ F →+* MvPolynomial σ ℂ := MvPolynomial.map (algebraMap F ℂ)
  let t := fun i => ev (r (X i))
  let n := fun i => ∑ j, A.adjugate i j * v j
  have hc : (∑ i, r (n i) * basis i) = r A.det * s := trace_clear b basis hb s A v hA hv
  have he (p : MvPolynomial σ F) : eval t (m p) = ev (r p) := by
    have ha : ev (r p) = aeval t p :=
      AlgHom.congr_fun (aeval_unique (ev.comp (IsScalarTower.toAlgHom F
        (MvPolynomial σ F) B))) p
    rw [ha]
    exact (eval₂_eq_eval_map (algebraMap F ℂ) t p).symm
  have hn (i : ι) : traceNumerator (m.mapMatrix A) (fun j => m (v j)) i = m (n i) :=
    adjugate_sum_map m A v i
  rw [traceChart_eval]
  change (∑ i, eval t (traceNumerator (m.mapMatrix A) (fun j => m (v j)) i) *
    ev (basis i) * (ev (r A.det))⁻¹) = ev s
  have heq : (∑ i, ev (r (n i)) * ev (basis i)) = ev (r A.det) * ev s := by
    simpa only [map_sum ev, map_mul ev] using congrArg ev hc
  rw [← Finset.sum_mul]
  have hd' : ev (r A.det) ≠ 0 := hne
  rw [show (∑ i, eval t (traceNumerator (m.mapMatrix A) (fun j => m (v j)) i) *
      ev (basis i)) = ev (r A.det) * ev s from by
        rw [← heq]
        apply Finset.sum_congr rfl
        intro i _
        rw [hn, he]]
  rw [mul_comm (ev (r A.det)), mul_assoc, mul_inv_cancel₀ hd', mul_one]

end Q484.Projection

