import Q484.Criterion.Orbit
import Q484.Stopping.Detect
import Q484.Crystal.Unipotent

namespace Q484.Crystal

open MvPolynomial

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Correct all non-pure coordinates simultaneously. R only needs to be
a section over the image of W. The integral minor bound is needed for
its operator norm, not for this correction identity. -/
theorem pure_correction (W : Submodule ℂ E) (P : E →L[ℂ] H) (R : H →L[ℂ] E)
    (hR : ∀ v ∈ W, R (P v) ∈ W ∧ P (R (P v)) = P v)
    {x v : E} (hx : P x = 0) (hv : v ∈ W) :
    ∃ w ∈ W ⊓ LinearMap.ker P.toLinearMap,
      ‖x - w‖ ≤ (1 + ‖R‖ * ‖P‖) * ‖x-v‖ := by
  refine ⟨v - R (P v), ⟨W.sub_mem hv (hR v hv).1, ?_⟩, ?_⟩
  · change P (v - R (P v)) = 0
    rw [map_sub, (hR v hv).2, sub_self]
  have he := P.le_opNorm (x - v)
  rw [map_sub, hx, zero_sub, norm_neg] at he
  rw [show x - (v - R (P v)) = x - v + R (P v) by abel, add_mul, one_mul, mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))))

/-- The sequence in §7 consists of removing marks, correcting into
the intersection, applying the pure block action, then restoring marks. -/
theorem separate_pure (W : Submodule ℂ E) (P : E →L[ℂ] H) (R : H →L[ℂ] E)
    (hR : ∀ v ∈ W, R (P v) ∈ W ∧ P (R (P v)) = P v)
    (L D G : E →L[ℂ] E)
    (hL : ∀ v ∈ W, L v ∈ W)
    (hD : ∀ v ∈ W ⊓ LinearMap.ker P.toLinearMap, D v ∈ W ⊓ LinearMap.ker P.toLinearMap)
    (hG : ∀ v ∈ W, G v ∈ W)
    {x v : E} (hx : P (L x) = 0) (hv : v ∈ W) :
    ∃ w ∈ W, ‖G (D (L x)) - w‖ ≤
      ‖G‖ * (‖D‖ * ((1 + ‖R‖ * ‖P‖) * (‖L‖ * ‖x-v‖))) := by
  obtain ⟨u, hu, he⟩ := pure_correction W P R hR hx (hL v hv)
  obtain ⟨hdu, hd⟩ := Q484.Criterion.orbitApprox (W ⊓ LinearMap.ker P.toLinearMap)
    (fun _ : Unit => D) (fun _ => hD) (h := L x) hu (fun _ => D (L x)) (fun _ => rfl) ()
  refine ⟨G (D u), hG _ hdu.1, ?_⟩
  rw [← map_sub]
  exact (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (hd.trans (mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_left (by rw [← map_sub]; exact L.le_opNorm _)
        (by positivity))) (norm_nonneg _))) (norm_nonneg _))

/-- Finite test tuples suffice uniformly in the varying subspace. A is
the action on the symmetric power. The coordinate witnesses below are
the matrix coefficients modulo the subspace. -/
theorem finite_pure_tests (d : ℕ) :
    ∃ s : Finset (Fin 5 → ℤ), ∀ (W : Submodule ℂ E)
      (A : Matrix (Fin 2) (Fin 2) ℂ → E → E),
      (∀ x ∈ W, ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.det = 1 → A M x ∉ W →
        ∃ p : MvPolynomial (Fin 5) ℂ, p.totalDegree ≤ d ∧ p ≠ 0 ∧
          ∀ z, A (fiveShears z) x ∈ W → eval z p = 0) →
      (∀ b ∈ s, ∀ x ∈ W, A (fiveShears (fun i => (b i : ℂ))) x ∈ W) →
      ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.det = 1 → ∀ x ∈ W, A M x ∈ W := by
  obtain ⟨s, _, hs⟩ := Q484.Stopping.finite_integral_tests
    (1 : MvPolynomial (Fin 5) ℂ) one_ne_zero d
  refine ⟨s, ?_⟩
  intro W A witness h M hM x hx
  by_contra bad
  obtain ⟨p, hp, hn, he⟩ := witness x hx M hM bad
  exact hn (hs p hp (fun b hb => he _ (h b hb x hx)))

/-- A coordinate of the quotient separates a failure of stability. The
degree bound is required on the action, independently of the subspace. -/
theorem finite_action_tests (d : ℕ) :
    ∃ s : Finset (Fin 5 → ℤ), ∀ (W : Submodule ℂ E)
      (A : Matrix (Fin 2) (Fin 2) ℂ → E → E),
      (∀ (x : E) (f : E →ₗ[ℂ] ℂ), ∃ p : MvPolynomial (Fin 5) ℂ,
        p.totalDegree ≤ d ∧ ∀ z, eval z p = f (A (fiveShears z) x)) →
      (∀ b ∈ s, ∀ x ∈ W, A (fiveShears (fun i => (b i : ℂ))) x ∈ W) →
      ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.det = 1 → ∀ x ∈ W, A M x ∈ W := by
  obtain ⟨s, hs⟩ := finite_pure_tests (E := E) d
  refine ⟨s, fun W A action => hs W A ?_⟩
  intro x hx M hM bad
  obtain ⟨z, hz⟩ := fiveShears_surj M hM
  let b := Module.Free.chooseBasis ℂ (E ⧸ W)
  have hn : W.mkQ (A M x) ≠ 0 := fun h => bad ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨i, hi⟩ : ∃ i, b.coord i (W.mkQ (A M x)) ≠ 0 := by
    by_contra! h
    apply hn
    apply b.repr.injective
    rw [map_zero]
    ext i
    exact h i
  obtain ⟨p, hp, he⟩ := action x ((b.coord i).comp W.mkQ)
  refine ⟨p, hp, ?_, ?_⟩
  · intro h
    have e := he z
    rw [h, map_zero, hz] at e
    exact hi e.symm
  · intro w hw
    have hw' : W.mkQ (A (fiveShears w) x) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
    rw [he, LinearMap.comp_apply, hw', map_zero]

end Q484.Crystal
