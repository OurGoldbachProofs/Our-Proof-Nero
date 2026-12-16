import Q484.Mixed.TorusRing
import Q484.Mixed.Torus

namespace Q484.Mixed
open MvPolynomial
noncomputable section
variable {K ι : Type} [Field K]

def torusPolynomial : MvPolynomial ι K →ₐ[K] torusRing K ι :=
  aeval (fun i => torusVariable (K := K) (i,true))

theorem torusPolynomial_X (i : ι) :
    torusPolynomial (X i : MvPolynomial ι K) = torusVariable (i,true) :=
  aeval_X _ _

/-- Clearing inverse coordinates uses only units of the presented coordinate ring. -/
theorem laurent_clear (f : torusRing K ι) :
    ∃ p q : MvPolynomial ι K, IsUnit (torusPolynomial q) ∧
      f * torusPolynomial q = torusPolynomial p := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective f
  let π := Ideal.Quotient.mkₐ K (torusRelations K ι)
  change ∃ p q : MvPolynomial ι K, IsUnit (torusPolynomial q) ∧
    π g * torusPolynomial q = torusPolynomial p
  induction g using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c, 1, by rw [map_one]; exact isUnit_one, ?_⟩
    rw [map_one, mul_one]
    exact (π.commutes c).trans (torusPolynomial.commutes c).symm
  | add g h hg hh =>
    obtain ⟨p,q,hq,he⟩ := hg
    obtain ⟨r,s,hs,hd⟩ := hh
    refine ⟨p*s+r*q, q*s, by rw [map_mul]; exact hq.mul hs, ?_⟩
    simp only [map_add, map_mul]
    rw [← he, ← hd]
    ring
  | mul_X g j hg =>
    obtain ⟨p,q,hq,he⟩ := hg
    rcases j with ⟨i, b⟩
    have hv : π (X (i,b)) = torusVariable (i,b) := rfl
    rw [map_mul, hv]
    cases b
    · refine ⟨p, q * X i, ?_, ?_⟩
      · rw [map_mul, torusPolynomial_X]
        exact hq.mul (isUnit_iff_exists_inv.mpr
          ⟨torusVariable (i,false), torusVariable_mul i⟩)
      · rw [map_mul, torusPolynomial_X, ← he]
        calc
          _ = π g * torusPolynomial q *
              (torusVariable (i,true) * torusVariable (i,false)) := by ring
          _ = _ := by rw [torusVariable_mul, mul_one]
    · refine ⟨p * X i, q, hq, ?_⟩
      rw [map_mul, torusPolynomial_X, ← he]
      ring

theorem torusPoint_polynomial (x : ι → Kˣ) (p : MvPolynomial ι K) :
    torusPoint x (torusPolynomial p) = eval (fun i => (x i : K)) p := by
  have h : (torusPoint (K := K) x).comp torusPolynomial =
      aeval (R := K) (fun i => (x i : K)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, torusPolynomial_X, torusPoint_var, aeval_X]
    rfl
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using DFunLike.congr_fun h p

/-- Section 5.1. Even omitting the identity from the list of powers,
the orbit has zero vanishing ideal in the Laurent coordinate algebra. -/
theorem laurent_cyclic_dense [Fintype ι] (x : ι → Kˣ)
    (hind : ∀ z : ι → ℤ, (∏ i, (x i : K) ^ z i) = 1 → z = 0)
    (f : torusRing K ι) (hf : ∀ n : ℕ, 0 < n → torusPoint (fun i => x i ^ n) f = 0) :
    f = 0 := by
  classical
  obtain ⟨p,q,hq,he⟩ := laurent_clear f
  let a : (ι →₀ ℕ) → K := fun d => ∏ i, (x i : K) ^ d i
  have ha := torus_monomial_injective (fun i => (x i : K)) (fun i => (x i).ne_zero) hind
  have h : ∀ n : ℕ, ∑ d ∈ p.support, (p.coeff d * a d) * a d ^ n = 0 := by
    intro n
    have hp := congrArg (torusPoint (K := K) (fun i => x i ^ (n+1))) he
    rw [map_mul, hf _ (Nat.succ_pos n), zero_mul, torusPoint_polynomial,
      MvPolynomial.eval_eq'] at hp
    refine Eq.trans ?_ hp.symm
    refine Finset.sum_congr rfl ?_
    intro d _
    rw [mul_assoc, ← pow_succ']
    unfold a
    rw [← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i _
    have hpow : (↑(x i ^ (n+1)) : K) = (x i : K) ^ (n+1) :=
      map_pow (Units.coeHom K) (x i) (n+1)
    rw [hpow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hz := geometric_coefficients_zero a ha p.support (fun d => p.coeff d * a d) h
  have hp : p = 0 := by
    ext d
    rw [AddMonoidAlgebra.coeff_zero]
    by_contra hd
    have hn : a d ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun i _ => pow_ne_zero _ (x i).ne_zero)
    exact mul_ne_zero hd hn (hz d (MvPolynomial.mem_support_iff.mpr hd))
  rw [hp, map_zero] at he
  obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp hq
  calc
    f = f * (torusPolynomial q * r) := by rw [hr, mul_one]
    _ = 0 := by rw [← mul_assoc, he, zero_mul]

end
end Q484.Mixed
