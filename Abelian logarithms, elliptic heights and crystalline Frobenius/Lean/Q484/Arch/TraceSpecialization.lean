import Q484.Arch.TraceChart

namespace Q484.Arch
open MvPolynomial

/-- Specialization is performed in the localized coordinate ring R.
No evaluation map on the function field at a closed point is needed. -/
theorem trace_specialization {ι σ R K L : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Field K] [Field L] [Algebra K L] [Module.Finite K L]
    [Algebra.IsSeparable K L] (b : Module.Basis ι K L) (x : L)
    (f : MvPolynomial σ ℂ →+* K)
    (A : Matrix ι ι (MvPolynomial σ ℂ)) (v : ι → MvPolynomial σ ℂ)
    (hA : f.mapMatrix A = Algebra.traceMatrix K b)
    (hv : ∀ i, f (v i) = Algebra.trace K L (b i * x))
    (g : MvPolynomial σ ℂ →+* R) (j : R →+* L) (hj : Function.Injective j)
    (hg : ∀ p, j (g p) = algebraMap K L (f p))
    (basis : ι → R) (s δ : R) (hb : ∀ i, j (basis i) = b i) (hs : j s = x)
    (hδ : δ * g A.det = 1) (ev : R →+* ℂ) (t : σ → ℂ)
    (ht : ∀ p, ev (g p) = eval t p) :
    let z : (σ ⊕ ι ⊕ Unit) → ℂ := Sum.elim t (Sum.elim (fun i => ev (basis i))
      (fun _ => ev δ))
    eval z (traceChart A v) = ev s := by
  intro z
  obtain ⟨hne, hx⟩ := traceBasis_recover_map b x f A v hA hv
  have hi : j δ = algebraMap K L (f A.det)⁻¹ := by
    have he := congrArg j hδ
    rw [map_mul, hg, map_one] at he
    apply mul_right_cancel₀ ((map_ne_zero (algebraMap K L)).mpr hne)
    rw [he, ← map_mul, inv_mul_cancel₀ hne, map_one]
  have hp : (∑ i, g (traceNumerator A v i) * basis i * δ) = s := by
    apply hj
    rw [map_sum, hs, ← hx]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_mul, hg, hb, hi, Algebra.smul_def, map_mul]
    unfold traceNumerator
    ring
  rw [traceChart_eval, ← hp, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_mul, ht]
  rfl

end Q484.Arch
