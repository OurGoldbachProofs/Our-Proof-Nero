import Q473Plus.Lie.RepSystem
import Q473Plus.Lie.RepBasis
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix MvPolynomial
variable {r d : ℕ} {R : Type} [CommRing R] (x : RepVar r d → R)

theorem rows_pred {σ : Type} (P : SyntaxPoly σ → Prop)
    (g : Fin r → List (SyntaxPoly σ)) :
    (∀ z ∈ rows g, P z) ↔ ∀ i, ∀ z ∈ g i, P z := by
  simp [rows,List.mem_flatten,List.mem_ofFn]
  all_goals aesop

theorem repSystem_iff (m : ℕ) (P : R → Prop) :
    (∀ z ∈ repSystem r d m, P (valueAt x z)) ↔
      (∀ i j a b, P ((∑ k, constants x k i j * matrices x k a b) -
        (matrices x i * matrices x j - matrices x j * matrices x i) a b)) ∧
      ∀ w ∈ words (repB (r := r) (d := d)) m, ∀ a,
        P ((repLin (matrices x) (vec (evRep x) w) *ᵥ vectorAt x) a) := by
  simp only [repSystem,List.forall_mem_append,rows_pred,List.forall_mem_singleton,
    List.forall_mem_flatMap,eval_identity,eval_action,repLin_apply]

theorem op_single (i j k : Fin r) :
    op (evRep x) repB (Pi.single i 1) (Pi.single j 1) k = constants x k i j := by
  change (∑ s, ∑ t, evRep x (poly id (repB k s t)) *
      (Pi.single i 1 : Fin r → R) s * (Pi.single j 1 : Fin r → R) t) = _
  simp [Pi.single_apply,constants,repB,evRep,poly]

theorem rep_relation :
    (∀ i j a b, (∑ k, constants x k i j * matrices x k a b) -
      (matrices x i * matrices x j - matrices x j * matrices x i) a b = 0) ↔
      ∀ u v, repLin (matrices x) (op (evRep x) repB u v) =
        repLin (matrices x) u * repLin (matrices x) v -
        repLin (matrices x) v * repLin (matrices x) u := by
  constructor
  · intro h
    apply rep_of_basis
    intro i j
    rw [repLin_single,repLin_single,repLin_apply]
    ext a b
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,op_single]
    exact sub_eq_zero.mp (h i j a b)
  · intro h i j a b
    have e := h (Pi.single i 1) (Pi.single j 1)
    rw [repLin_single,repLin_single,repLin_apply] at e
    apply sub_eq_zero.mpr
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,op_single] using
      congrArg (fun M => M a b) e

theorem rep_zero (m : ℕ) (exactEq : ∀ z ∈ repSystem r d m, valueAt x z = 0) :
    (∀ u v, repLin (matrices x) (op (evRep x) repB u v) =
        repLin (matrices x) u * repLin (matrices x) v -
        repLin (matrices x) v * repLin (matrices x) u) ∧
    ∀ y ∈ layer (op (evRep x) repB) ⊤ m, repLin (matrices x) y *ᵥ vectorAt x = 0 := by
  obtain ⟨h,g⟩ := (repSystem_iff x m (· = 0)).mp exactEq
  refine ⟨(rep_relation x).mp h,?_⟩
  apply word_induction (evRep x) repB m (fun y => repLin (matrices x) y *ᵥ vectorAt x = 0)
  · simp
  · intro u v hu hv
    rw [map_add,Matrix.add_mulVec,hu,hv,add_zero]
  · intro a u hu
    rw [map_smul,Matrix.smul_mulVec,hu,smul_zero]
  · intro w hw
    exact funext (g w hw)
end Q473Plus.Lie.Grid.Model
