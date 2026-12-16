import Q484.Stopping.VectorDetect
import Q484.Stopping.TensorAction

namespace Q484.General
open MvPolynomial Filter Q484.Stopping

variable {θ κ α : Type} [Finite θ] [Fintype κ] [DecidableEq κ]

private theorem eval_integral_cast (b : θ → ℤ) (p : MvPolynomial θ ℤ) :
    eval (fun j => (b j : ℂ)) (MvPolynomial.map (Int.castRingHom ℂ) p) =
      Int.castRingHom ℂ (eval b p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, eval_X, Int.coe_castRingHom]

private theorem matrix_expansion (T : Matrix κ κ (MvPolynomial θ ℤ))
    (x : θ → ℂ) (v : κ → ℂ) :
    (∑ ij : κ × κ, eval x (MvPolynomial.map (Int.castRingHom ℂ) (T ij.1 ij.2)) •
      tensorMatrixUnit ij v) =
      (T.map (eval₂Hom (Int.castRingHom ℂ) x)).mulVec v := by
  funext i
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [Finset.sum_apply, tensorMatrixUnit, Matrix.mulVec, dotProduct, eval_map]
  <;> rfl

private theorem integral_expansion (T : Matrix κ κ (MvPolynomial θ ℤ))
    (b : θ → ℤ) (v : κ → ℂ) :
    (∑ ij : κ × κ, eval (fun j => (b j : ℂ))
      (MvPolynomial.map (Int.castRingHom ℂ) (T ij.1 ij.2)) • tensorMatrixUnit ij v) =
      ((T.map (eval b)).map (Int.castRingHom ℂ)).mulVec v := by
  funext i
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [eval_integral_cast]
  simp [Finset.sum_apply, tensorMatrixUnit, Matrix.mulVec, dotProduct]

/-- Fixed nonsingular integer tests suffice even when the subspaces vary.
The conclusion also covers singular complex parameters. -/
theorem eventual_matrix_invariance (T : Matrix κ κ (MvPolynomial θ ℤ))
    (hT : T.det ≠ 0) (l : Filter α) (W : α → Submodule ℂ (κ → ℂ))
    (tests : ∀ b : θ → ℤ, (T.map (eval b)).det ≠ 0 →
      ∀ᶠ n in l, ∀ v ∈ W n, ((T.map (eval b)).map (Int.castRingHom ℂ)).mulVec v ∈ W n) :
    ∀ᶠ n in l, ∀ v ∈ W n, ∀ x : θ → ℂ,
      (T.map (eval₂Hom (Int.castRingHom ℂ) x)).mulVec v ∈ W n := by
  classical
  let p := fun ij : κ × κ => MvPolynomial.map (Int.castRingHom ℂ) (T ij.1 ij.2)
  let d := Finset.univ.sup (fun ij => (p ij).totalDegree)
  have hp (ij : κ × κ) : (p ij).totalDegree ≤ d :=
    Finset.le_sup (f := fun a => (p a).totalDegree) (Finset.mem_univ ij)
  have hi : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h
    exact_mod_cast (show (a : ℂ) = (b : ℂ) from h)
  have hD : MvPolynomial.map (Int.castRingHom ℂ) T.det ≠ 0 :=
    fun h => hT (MvPolynomial.map_injective _ hi (h.trans (map_zero _).symm))
  by_contra h
  have fail : ∃ᶠ n in l, ∃ v ∈ W n, ∃ x : θ → ℂ,
      (∑ ij, eval x (p ij) • tensorMatrixUnit ij v) ∉ W n := by
    simpa only [p, matrix_expansion, Filter.Frequently, not_exists, not_and, not_not] using h
  obtain ⟨b, hb, hf⟩ := frequently_fixed_invariance_test _ hD d p hp tensorMatrixUnit l W fail
  have hdet : (T.map (eval b)).det ≠ 0 := by
    intro hz
    apply hb
    rw [eval_integral_cast, RingHom.map_det]
    exact (congrArg (Int.castRingHom ℂ) hz).trans (map_zero _)
  obtain ⟨n, ⟨v, hv, hfail⟩, hn⟩ := (hf.and_eventually (tests b hdet)).exists
  apply hfail
  simpa only [p, integral_expansion] using hn v hv

end Q484.General
