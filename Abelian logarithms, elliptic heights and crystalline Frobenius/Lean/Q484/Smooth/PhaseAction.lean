import Q484.Compression.RetainedExp

noncomputable section
namespace Q484.Smooth
open Q484.Compression MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (full : Finset σ) (m J : ℕ)

theorem retained_product (P Q : MvPolynomial σ ℂ) :
    retainedMatrix full m J (polyMul (P * Q)) =
      retainedMatrix full m J (polyMul P) * retainedMatrix full m J (polyMul Q) := by
  let e : RetainedBox full m J → σ →₀ ℕ := fun i => i.val.val
  have he : Function.Injective e := fun _ _ h => Subtype.ext
    ((ExponentBox.inclusion full m (J + full.card * (m-1))).injective h)
  have hm : polyMul (P * Q) = (polyMul P).comp (polyMul Q) := by
    apply LinearMap.ext
    intro f
    exact mul_assoc P Q f
  rw [hm]
  symm
  apply polyMatrix_mul_of_zero e (polyMul P) (polyMul Q) he
  intro j d _ hd i
  apply polyMul_coeff_of_not_le
  intro h
  have hdeg : d.degree ≤ (e i).degree := by
    have hh := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
    rw [map_add] at hh
    exact (Nat.le_add_left _ _).trans_eq hh
  have hp : blockDegree fullᶜ d ≤ blockDegree fullᶜ (e i) :=
    Finset.sum_le_sum fun x _ => h x
  exact hd ⟨⟨⟨d, fun x hx => (h x).trans_lt (i.val.full_lt x hx),
    hdeg.trans_lt i.val.degree_lt⟩, hp.trans_lt i.property⟩, rfl⟩

def phaseLinear (v : σ → ℂ) : MvPolynomial σ ℂ := ∑ i, C (v i) * X i

theorem phaseLinear_coeff (v : σ → ℂ) : (phaseLinear v).coeff 0 = 0 := by
  rw [← MvPolynomial.constantCoeff_eq]
  simp [phaseLinear]

def phaseAction (u : ℂ × (σ → ℂ)) :
    Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ :=
  Complex.exp u.1 • retainedMatrix full m J (polyMul
    (phaseCoupling (J + full.card * (m-1)) expWeight (phaseLinear u.2)))

theorem phaseAction_zero : phaseAction full m J 0 = 1 := by
  have hz : phaseLinear (0 : σ → ℂ) = 0 := by simp [phaseLinear]
  have h : retainedMatrix full m J (polyMul
      (phaseCoupling (J + full.card * (m-1)) expWeight (0 : MvPolynomial σ ℂ))) =
      retainedMatrix full m J (polyMul 1) := by
    apply retained_coeff_eq
    intro d hd
    have he : phaseCoupling (J + full.card * (m-1)) expWeight (0 : MvPolynomial σ ℂ) = 1 := by
      unfold phaseCoupling
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_le _ |>.trans_lt hd))]
      · simp [expWeight]
      · intro k _ hk
        rw [zero_pow hk, mul_zero]
    rw [he]
  change Complex.exp 0 • retainedMatrix full m J (polyMul
    (phaseCoupling (J + full.card * (m-1)) expWeight (phaseLinear (0 : σ → ℂ)))) = _
  rw [Complex.exp_zero, one_smul, hz, h]
  ext i j
  let e : RetainedBox full m J → σ →₀ ℕ := fun a => a.val.val
  have he : Function.Injective e := fun _ _ h => Subtype.ext
    ((ExponentBox.inclusion full m (J + full.card * (m-1))).injective h)
  change ((1 : MvPolynomial σ ℂ) * monomial (e j) 1).coeff (e i) = _
  rw [one_mul, coeff_monomial, Matrix.one_apply]
  simp [he.eq_iff, eq_comm]

theorem phaseAction_add (u v : ℂ × (σ → ℂ)) :
    phaseAction full m J (u + v) = phaseAction full m J u * phaseAction full m J v := by
  have ha : phaseLinear (u.2 + v.2) = phaseLinear u.2 + phaseLinear v.2 := by
    simp [phaseLinear, add_mul, Finset.sum_add_distrib]
  have h := retained_exp_add full m J _ _ (phaseLinear_coeff u.2) (phaseLinear_coeff v.2)
  dsimp only at h
  simp only [phaseAction, Prod.fst_add, Prod.snd_add, ha, h, retained_product,
    Complex.exp_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (Complex.exp u.1) (Complex.exp v.1)]

end Q484.Smooth
