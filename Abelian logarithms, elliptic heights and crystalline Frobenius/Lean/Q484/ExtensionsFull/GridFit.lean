import Q484.Tensor.Cartesian
import Q484.Tensor.Conjugate

namespace Q484.ExtensionsFull
open Q484.Tensor MvPolynomial
open scoped Classical
variable {F K V : Type} [Field F] [CharZero F] [NormedField K]
    [Fintype V] [DecidableEq V]

theorem gridEvalCast (σ : F →+* K) (x : V → F) (p : MvPolynomial V F) :
    σ (eval x p) = eval (σ ∘ x) (MvPolynomial.map σ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, map_X, eval_X, hf, Function.comp_apply]

noncomputable def gridCoeff {size : ℕ} (σ : F →+* K) (grid : V → Fin size → ℤ)
    (x : V → K) (node : V → Fin size) : K :=
  ∏ a, (Lagrange.basis Finset.univ (fun j => σ (grid a j : F)) (node a)).eval (x a)

theorem gridFit {t d size : ℕ} (σ : F →+* K)
    (ultra : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (grid : V → Fin size → ℤ) (hinj : ∀ a, Function.Injective (grid a))
    (hsize : t*d < size) (x : V → K)
    (p : Fin t → MvPolynomial V F) (hp : ∀ i, (p i).totalDegree ≤ d)
    (M : Fin t → F) {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 ≤ δ) (hdB : δ ≤ B)
    (hf : ∀ i, ‖σ (M i)‖ ≤ B)
    (he : ∀ i, ‖σ (M i) - eval x (MvPolynomial.map σ (p i))‖ ≤ δ) :
    ‖σ (∏ i, M i) - ∑ node : V → Fin size, gridCoeff σ grid x node *
      σ (∏ i, eval (fun a => (grid a (node a) : F)) (p i))‖ ≤ δ * B^t := by
  let z : V → Fin size → K := fun a j => σ (grid a j : F)
  have hz (a) : Function.Injective (z a) :=
    fun _ _ h => hinj a (Int.cast_injective (α := F) (σ.injective h))
  have hh : (∏ i, MvPolynomial.map σ (p i)).totalDegree < Fintype.card (Fin size) := by
    rw [Fintype.card_fin]
    refine lt_of_le_of_lt ((totalDegree_finsetProd _ _).trans ?_) hsize
    have h (i : Fin t) : (MvPolynomial.map σ (p i)).totalDegree ≤ d := by
      simpa only [totalDegree, support_map_of_injective _ σ.injective] using hp i
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have hg (i) : ‖eval x (MvPolynomial.map σ (p i))‖ ≤ B := by
    have h := ultra (σ (M i)) (-(σ (M i) - eval x (MvPolynomial.map σ (p i))))
    rw [norm_neg,← sub_eq_add_neg,sub_sub_cancel] at h
    exact h.trans (max_le (hf i) ((he i).trans hdB))
  have err := conjugate_path_error ultra Finset.univ (fun i => σ (M i))
    (fun i => eval x (MvPolynomial.map σ (p i))) hB hd
    (fun i _ => hf i) (fun i _ => hg i) (fun i _ => he i)
  have interp := sampleCartesianPolynomial _ hh x z hz
  simp only [map_prod] at interp
  rw [Finset.card_univ,Fintype.card_fin,interp] at err
  simp only [map_prod, gridEvalCast]
  refine le_trans (le_of_eq ?_) err
  congr 2
  exact Finset.sum_congr rfl fun node _ => mul_comm _ _

#print axioms gridFit
end Q484.ExtensionsFull

