import Q484.Readout.AlgebraicJet
import Q484.Local.WeightedLetterIdentity

namespace Q484.PositiveSection
open Q484.Local Q484.Readout MvPolynomial
open scoped Classical
variable {F R σ : Type} [Field F] [CharZero F] [CommRing R] [Algebra F R] {d : ℕ}
    (D : Fin d → Derivation F R R) (ev : R →ₐ[F] F)

private theorem zeroWordScalar (a : F) (s : R) (k : Fin d → ℕ) :
    algebraicJet (fun i => D i) ev (algebraMap F R a * s) k =
      a * algebraicJet (fun i => D i) ev s k := by
  have hw (n : ℕ) (w : Fin n → Fin d) (t : R) :
      wordDeriv (fun i => D i) w (algebraMap F R a * t) =
        algebraMap F R a * wordDeriv (fun i => D i) w t := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih =>
      rw [wordDeriv, wordDeriv, ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
      exact ih _ _
  unfold algebraicJet wordCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  split
  · simp only [hw, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply, mul_div_assoc]
  · rw [mul_zero]

set_option maxHeartbeats 1800000 in
theorem zeroWordJetOfRing
    (hmul : ∀ s t : R, algebraicJet (fun i => D i) ev (s*t) =
      jetConvolution (algebraicJet (fun i => D i) ev s) (algebraicJet (fun i => D i) ev t))
    (hadd : ∀ s t : R, algebraicJet (fun i => D i) ev (s+t) =
      algebraicJet (fun i => D i) ev s + algebraicJet (fun i => D i) ev t)
    (hconst : ∀ a : F, algebraicJet (fun i => D i) ev (algebraMap F R a) =
      fun k => if k = 0 then a else 0)
    (x : σ → R) (q : MvPolynomial σ F) :
    algebraicJet (fun i => D i) ev (aeval x q) =
      letterCoeff q (fun i => algebraicJet (fun j => D j) ev (x i)) := by
  let jet := fun r => algebraicJet (fun i => D i) ev r
  let b := fun i => jet (x i)
  have hone : jet 1 = fun k => if k = 0 then 1 else 0 := by
    simpa only [map_one] using hconst 1
  have hzero : jet 0 = 0 := by
    funext k; simpa [jet] using congrFun (hconst 0) k
  have hp (i : σ) (n : ℕ) : jet (x i ^ n) = letterPower (b i) n := by
    induction n with
    | zero => rw [pow_zero]; exact hone
    | succ n ih =>
      rw [pow_succ, show ∀ r s, jet (r*s) = jetConvolution (jet r) (jet s) from
        hmul, ih]
      rfl
  have hm (m : σ →₀ ℕ) (l : List σ) :
      jet ((l.map fun i => x i ^ m i).prod) = letterProduct b m l := by
    induction l with
    | nil => exact hone
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, show ∀ r s, jet (r*s) = jetConvolution (jet r) (jet s)
        from hmul, hp, ih]
      rfl
  have hsum (s : Finset (σ →₀ ℕ)) (f : (σ →₀ ℕ) → R) :
      jet (∑ m ∈ s, f m) = ∑ m ∈ s, jet (f m) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hzero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        show ∀ r t, jet (r+t) = jet r + jet t from hadd, ih]
  funext k
  change jet (aeval x q) k = letterCoeff q b k
  conv_lhs => rw [q.as_sum, map_sum]
  rw [hsum, Finset.sum_apply, letterCoeff]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [aeval_monomial]
  have he : jet (∏ i ∈ m.support, x i ^ m i) = letterProduct b m m.support.toList := by
    simpa using hm m m.support.toList
  exact (zeroWordScalar D ev (q.coeff m) (∏ i ∈ m.support, x i ^ m i) k).trans
    (congrArg (fun y : (Fin d → ℕ) → F => q.coeff m * y k) he)

end Q484.PositiveSection



