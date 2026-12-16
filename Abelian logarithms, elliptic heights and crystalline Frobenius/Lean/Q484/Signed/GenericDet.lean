import Q484.Signed.RankOneDegree
import Q484.Signed.RankOneInvariant

namespace Q484.Signed

noncomputable section
open MvPolynomial
variable {ι K : Type*} [Field K]

private abbrev ambient (ι K : Type*) [Field K] :=
  MvPolynomial (Sym2 ι ⊕ ι) K

private def perturb : MvPolynomial (Sym2 ι) K →ₐ[K] Polynomial (ambient ι K) :=
  aeval (fun z => Polynomial.C (X (Sum.inl z)) +
    Polynomial.X * Polynomial.C (Sym2.lift
      ⟨fun i j => X (Sum.inr i) * X (Sum.inr j), fun _ _ => mul_comm _ _⟩ z))

set_option maxHeartbeats 800000 in
private theorem specializePerturb (x : Sym2 ι → MvPolynomial (Sym2 ι) K)
    (v : ι → MvPolynomial (Sym2 ι) K) (t : MvPolynomial (Sym2 ι) K)
    (f : MvPolynomial (Sym2 ι) K) :
    Polynomial.eval₂RingHom
      (aeval (Sum.elim x v) : ambient ι K →ₐ[K] MvPolynomial (Sym2 ι) K).toRingHom t
      (perturb f) =
    aeval (fun z => x z + t * (Sym2.lift
      ⟨fun i j => v i * v j, fun _ _ => mul_comm _ _⟩ z)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [perturb, Polynomial.algebraMap_apply]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f z hf =>
    rw [map_mul, map_mul, hf, map_mul]
    refine congrArg (HMul.hMul _) ?_
    induction z using Sym2.ind with
    | _ i j =>
      simp [perturb, Sym2.lift]
      exact mul_comm _ _

variable [Fintype ι] [DecidableEq ι]

private theorem perturbConstant (f : MvPolynomial (Sym2 ι) K)
    (h : (perturb f).natDegree = 0) : ∃ c : K, f = C c := by
  apply rankOneConstant f
  intro x v t
  have ht := specializePerturb x v t f
  have hz := specializePerturb x v 0 f
  rw [Polynomial.eq_C_of_natDegree_eq_zero h] at ht hz
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, zero_mul, add_zero] at ht hz
  exact ht.symm.trans hz

theorem genericSymmDetIrreducible (ι K : Type*) [Fintype ι] [DecidableEq ι] [Field K]
    [Nonempty ι] :
    Irreducible (Matrix.det (Matrix.of fun i j : ι =>
      (X s(i,j) : MvPolynomial (Sym2 ι) K))) := by
  let D := Matrix.det (Matrix.of fun i j : ι =>
    (X s(i,j) : MvPolynomial (Sym2 ι) K))
  have ev (x : Sym2 ι → K) :
      aeval x D = Matrix.det (Matrix.of fun i j : ι => x s(i,j)) := by
    unfold D
    rw [AlgHom.map_det]
    apply congrArg Matrix.det
    ext i j
    exact aeval_X x s(i,j)
  have hD : D ≠ 0 := by
    let y : Sym2 ι → K := fun z => if z.IsDiag then 1 else 0
    have hy : (Matrix.of fun i j : ι => y s(i,j)) = 1 := by
      ext i j
      simp [y, Sym2.mk_isDiag_iff, Matrix.one_apply]
    intro h
    have e := ev y
    rw [h, map_zero, hy, Matrix.det_one] at e
    exact zero_ne_one e
  have hd : (perturb D).natDegree ≤ 1 := by
    unfold D
    rw [AlgHom.map_det]
    let A : Matrix ι ι (ambient ι K) := Matrix.of fun i j => X (Sum.inl s(i,j))
    let v : ι → ambient ι K := fun i => X (Sum.inr i)
    have e : (perturb (ι := ι) (K := K)).toRingHom.mapMatrix
        (Matrix.of fun i j : ι => X s(i,j)) =
        Matrix.of fun i j => Polynomial.C (A i j) +
          Polynomial.X * Polynomial.C (v i * v j) := by
      apply Matrix.ext
      intro i j
      change perturb (X s(i,j) : MvPolynomial (Sym2 ι) K) = _
      unfold perturb
      rw [aeval_X]
      rfl
    exact (congrArg (fun M => (Matrix.det M).natDegree) e).trans_le (rankOneDegree A v)
  have hu (f g : MvPolynomial (Sym2 ι) K) (he : D = f * g)
      (hf : (perturb f).natDegree = 0) : IsUnit f := by
    obtain ⟨c, rfl⟩ := perturbConstant f hf
    have hc : c ≠ 0 := by
      intro h
      apply hD
      rw [he, h, map_zero, zero_mul]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  change Irreducible D
  constructor
  · intro h
    have e := ev (fun _ => 0)
    have hz : (Matrix.of fun _ _ : ι => (0 : K)) = 0 := rfl
    rw [hz, Matrix.det_zero] at e
    exact (h.map (aeval (fun _ : Sym2 ι => (0 : K)) : MvPolynomial (Sym2 ι) K →ₐ[K] K)).ne_zero e
  · intro f g he
    rw [he, map_mul] at hd
    by_cases hf : perturb f = 0
    · exact Or.inl (hu f g he (by simp [hf]))
    by_cases hg : perturb g = 0
    · exact Or.inr (hu g f (he.trans (mul_comm _ _)) (by simp [hg]))
    rw [Polynomial.natDegree_mul hf hg] at hd
    rcases show (perturb f).natDegree = 0 ∨ (perturb g).natDegree = 0 by omega with h | h
    · exact Or.inl (hu f g he h)
    · exact Or.inr (hu g f (he.trans (mul_comm _ _)) h)

end
end Q484.Signed
