import Q484.Crystal.PDCocycle

namespace Q484.Crystal
open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}

theorem pdIntegral_map (f : R →+* S) (x : R) (P : R[X]) :
    Finsupp.mapRange f f.map_zero (pdIntegral x P) = pdIntegral (f x) (P.map f) := by
  have ht : (taylor x P).map f = taylor (f x) (P.map f) := by
    change (P.comp (X + C x)).map f = (P.map f).comp (X + C (f x))
    rw [Polynomial.map_comp, Polynomial.map_add, map_X, map_C]
  rw [pdIntegral, ← pdPrimitive_baseChange, pdIntegral]
  congr 1
  ext n
  rw [Finsupp.mapRange_apply, pdExpansion_apply, pdExpansion_apply, ← ht, coeff_map,
    map_mul, map_natCast]

theorem pdEvaluate_change (h : DividedPowers I) (k : DividedPowers J)
    (f : R →+* S) (hf : h.IsDPMorphism k f) {δ : R} (hd : δ ∈ I)
    (a b : S) (ha : f δ = a*b) (hb : b ∈ J)
    (g : ℕ →₀ R) (t : ℕ →₀ S) (ht : ∀ n, t n = f (g n) * a^n) :
    f (pdEvaluate h δ g) = pdEvaluate k b t := by
  classical
  rw [pdEvaluate, pdEvaluate, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, map_sum]
  have sub : t.support ⊆ g.support := by
    intro n hn
    rw [Finsupp.mem_support_iff] at hn ⊢
    intro e
    simp [ht, e] at hn
  rw [Finset.sum_subset sub (fun n _ hn => by
    rw [Finsupp.notMem_support_iff.mp hn, zero_smul])]
  apply Finset.sum_congr rfl
  intro n _
  simp only [smul_eq_mul, map_mul, hf.map_dpow hd, ha, k.dpow_mul hb, ht, mul_assoc]

theorem pdEvaluate_map (h : DividedPowers I) (k : DividedPowers J)
    (f : R →+* S) (hf : h.IsDPMorphism k f) {δ : R} (hd : δ ∈ I) (g : ℕ →₀ R) :
    f (pdEvaluate h δ g) = pdEvaluate k (f δ) (Finsupp.mapRange f f.map_zero g) := by
  exact pdEvaluate_change h k f hf hd 1 (f δ) (one_mul _).symm
    (hf.1 (Ideal.mem_map_of_mem f hd)) g _ (fun n => by simp)

theorem pdIntegral_baseChange (h : DividedPowers I) (k : DividedPowers J)
    (f : R →+* S) (hf : h.IsDPMorphism k f) {δ : R} (hd : δ ∈ I) (x : R) (P : R[X]) :
    f (pdEvaluate h δ (pdIntegral x P)) =
      pdEvaluate k (f δ) (pdIntegral (f x) (P.map f)) := by
  rw [pdEvaluate_map h k f hf hd, pdIntegral_map]

theorem pdExpansion_affine (x a b d : S) (P : S[X]) (n : ℕ) :
    pdExpansion x (C d * P.comp (C a * X + C b)) n =
      d * pdExpansion (a*x+b) P n * a^n := by
  induction n generalizing d P with
  | zero =>
    have zero (z : S) (Q : S[X]) : pdExpansion z Q 0 = Q.eval z := by
      rw [pdExpansion_apply, Nat.factorial_zero, Nat.cast_one, mul_one]
      change (Q.comp (X + C z)).coeff 0 = _
      rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
    simp only [zero, eval_mul, eval_C, eval_comp, eval_add, eval_X, pow_zero, mul_one]
  | succ n ih =>
    have e : derivative (C d * P.comp (C a * X + C b)) =
        C (d*a) * (derivative P).comp (C a * X + C b) := by
      rw [derivative_mul, derivative_comp]
      simp [derivative_mul]
      ring
    rw [← pdDiff_apply, ← pdExpansion_derivative, e, ih, pdExpansion_derivative,
      pdDiff_apply, pow_succ]
    ring

theorem pdIntegral_affine (h : DividedPowers I) (k : DividedPowers J)
    (f : R →+* S) (hf : h.IsDPMorphism k f) {δ : R} (hd : δ ∈ I)
    (x : R) (y a b ε : S) (hx : f x = a*y+b) (ha : f δ = a*ε) (he : ε ∈ J)
    (P : R[X]) :
    f (pdEvaluate h δ (pdIntegral x P)) =
      pdEvaluate k ε (pdIntegral y (C a * (P.map f).comp (C a * X + C b))) := by
  apply pdEvaluate_change h k f hf hd a ε ha he
  intro n
  have hm := congrArg (fun t : ℕ →₀ S => t n) (pdIntegral_map f x P)
  change f (pdIntegral x P n) = pdIntegral (f x) (P.map f) n at hm
  rw [hm, hx]
  cases n with
  | zero => simp [pdIntegral]
  | succ n =>
    rw [pdIntegral, pdIntegral, pdPrimitive_succ, pdPrimitive_succ, pdExpansion_affine,
      pow_succ]
    ring

end Q484.Crystal
