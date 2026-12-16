import Q484.Crystal.GraphExtension
import Q484.Crystal.PlaneSpecialize

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {B k : Type*} [CommRing B] [Field k]

private abbrev Slots := Bool × Fin 3 × Bool

def graphEquations (W : WeierstrassCurve B) (P Q : Bool → MvPolynomial Bool B) :
    Slots → MvPolynomial Slots B
  | (false,j,i) => rename (fun l => (i,j,l)) (planeEquation W)
  | (true,j,i) => X (true,j,i) * rename (fun l => (false,j,l)) (Q i) -
      rename (fun l => (false,j,l)) (P i)

def graphDenominator (Q : Bool → MvPolynomial Bool B) : MvPolynomial Slots B :=
  ∏ j : Fin 3, ∏ i : Bool, rename (fun l => (false,j,l)) (Q i)

private theorem graph_eval (s : B →+* k) (z : Slots → k) (i : Bool) (j : Fin 3)
    (p : MvPolynomial Bool B) :
    eval z (map s (rename (fun l => (i,j,l)) p)) =
      eval (fun l => z (i,j,l)) (map s p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p l hp => simp only [map_mul, hp, rename_X, map_X, eval_X]

private theorem graph_plane (s : B →+* k) (W : WeierstrassCurve B) (v : Bool → k) :
    eval v (map s (planeEquation W)) = 0 ↔
      (W.map s).toAffine.Equation (v false) (v true) := by
  rw [planeEquation_map, WeierstrassCurve.Affine.equation_iff]
  simp only [planeEquation, planeCleared, map_sub, map_add, map_mul, map_pow,
    eval_C, eval_X, one_pow, mul_one, sub_eq_zero]

theorem graphDenominator_iff (s : B →+* k) (Q : Bool → MvPolynomial Bool B)
    (z : Slots → k) :
    eval z (map s (graphDenominator Q)) ≠ 0 ↔
      ∀ j i, eval (fun l => z (false,j,l)) (map s (Q i)) ≠ 0 := by
  simp only [graphDenominator, map_prod, graph_eval, Finset.prod_ne_zero_iff,
    Finset.mem_univ, forall_const]

private theorem graph_point (E : WeierstrassCurve.Affine k) [E.IsElliptic]
    (v : Bool → k) (h : E.Equation (v false) (v true)) :
    ∃ x ∈ affineOpen E, affineCoords E x = v := by
  refine ⟨.some _ _ (E.equation_iff_nonsingular.mp h),(fun he => by cases he),?_⟩
  funext i
  cases i <;> rfl

private theorem graph_curve (E : WeierstrassCurve.Affine k) (x : E.Point)
    (h : x ∈ affineOpen E) :
    E.Equation (affineCoords E x false) (affineCoords E x true) := by
  cases x with
  | zero => exact (h rfl).elim
  | some a b he => exact he.1

set_option maxHeartbeats 1200000 in
theorem graphEncoding_iff (s : B →+* k) (W : WeierstrassCurve B)
    [(W.map s).toAffine.IsElliptic] (P Q : Bool → MvPolynomial Bool B)
    (z : Slots → k) :
    ((∀ i, eval z (map s (graphEquations W P Q i)) = 0) ∧
      eval z (map s (graphDenominator Q)) ≠ 0) ↔
    ∃ x y : Fin 3 → (W.map s).toAffine.Point, ∀ j,
      onGraph (W.map s).toAffine (map s ∘ P) (map s ∘ Q) (x j) (y j) ∧
      affineCoords (W.map s).toAffine (x j) = (fun i => z (false,j,i)) ∧
      affineCoords (W.map s).toAffine (y j) = (fun i => z (true,j,i)) := by
  rw [graphDenominator_iff]
  let E := (W.map s).toAffine
  constructor
  · rintro ⟨eq,nz⟩
    have pts (i : Bool) (j : Fin 3) :
        ∃ x ∈ affineOpen E, affineCoords E x = (fun l => z (i,j,l)) := by
      refine graph_point E _ ((graph_plane s W (fun l => z (i,j,l))).mp ?_)
      rw [← graph_eval s z i j]
      exact eq (false,j,i)
    choose x hx ex using pts false
    choose y hy ey using pts true
    refine ⟨x,y,fun j => ⟨⟨hx j,?_,hy j,?_⟩,ex j,ey j⟩⟩
    · rw [ex j]
      exact nz j
    · intro i
      rw [ex j,ey j]
      apply (eq_div_iff (nz j i)).mpr
      simpa only [graphEquations, map_sub, map_mul, map_X, eval_X, graph_eval,
        sub_eq_zero, Function.comp_apply] using eq (true,j,i)
  · rintro ⟨x,y,h⟩
    constructor
    · rintro ⟨b,j,i⟩
      obtain ⟨⟨hx,nz,hy,eq⟩,ex,ey⟩ := h j
      cases b
      · simp only [graphEquations, graph_eval, graph_plane]
        cases i
        · have he := graph_curve E _ hx
          rw [ex] at he
          exact he
        · have he := graph_curve E _ hy
          rw [ey] at he
          exact he
      · simp only [graphEquations, map_sub, map_mul, map_X, eval_X, graph_eval,
          sub_eq_zero]
        have he := (eq_div_iff (nz i)).mp (eq i)
        rw [ex,ey] at he
        exact he
    · intro j
      rw [← (h j).2.1]
      exact (h j).1.2.1

end
end Q484.Crystal
