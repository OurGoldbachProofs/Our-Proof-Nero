import Q473Plus.Lie.EffectiveLift
import Q473Plus.Lie.WordDetect
import Q473Plus.Lie.PowerFixed
namespace Q473Plus.Lie.Greenberg
open Q473Plus.Cad.Skolem
theorem precision_pos (mb : SectionTheorem) {σ : Type} [Fintype σ] [Encodable σ]
    (F : List (SyntaxPoly σ)) : 0 < precision mb F := by
  by_contra h
  apply bound_spec (system F) (refutation mb F)
  refine ⟨fun _ => false,?_⟩
  intro k hk
  change k < precision mb F at hk
  omega
end Q473Plus.Lie.Greenberg

namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix MvPolynomial
abbrev RepVar (r d : ℕ) :=
  (Fin r × Fin r × Fin r) ⊕ (Fin r × Fin d × Fin d) ⊕ Fin d
variable {r d : ℕ}
def repB (k i j : Fin r) : SyntaxPoly (RepVar r d) := .var (.inl (k,i,j))
def repM (k : Fin r) (i j : Fin d) : SyntaxPoly (RepVar r d) := .var (.inr (.inl (k,i,j)))
def repV (i : Fin d) : SyntaxPoly (RepVar r d) := .var (.inr (.inr i))

def repIdentity (i j : Fin r) (a b : Fin d) : SyntaxPoly (RepVar r d) :=
  .sub (sumCode fun k => .mul (repB k i j) (repM k a b))
    (.sub (sumCode fun l => .mul (repM i a l) (repM j l b))
      (sumCode fun l => .mul (repM j a l) (repM i l b)))

def repAction (x : Fin r → SyntaxPoly (RepVar r d)) (a : Fin d) : SyntaxPoly (RepVar r d) :=
  sumCode fun b => .mul (sumCode fun k => .mul (x k) (repM k a b)) (repV b)

def repSystem (r d m : ℕ) : List (SyntaxPoly (RepVar r d)) :=
  (rows fun i => rows fun j => rows fun a => rows fun b => [repIdentity i j a b]) ++
  (words (repB (r := r) (d := d)) m).flatMap fun x => rows fun a => [repAction x a]

def repBound (mb : SectionTheorem) (d : ℕ) : ℕ :=
  (Finset.range (d^2+1)).sup fun r => precision mb (repSystem r d (d^2))

theorem repBound_le (mb : SectionTheorem) (h : r ≤ d^2) :
    precision mb (repSystem r d (d^2)) ≤ repBound mb d :=
  Finset.le_sup (f := fun r => precision mb (repSystem r d (d^2)))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

variable {R : Type} [CommRing R] (x : RepVar r d → R)
def constants (k i j : Fin r) := x (.inl (k,i,j))
def matrices (k : Fin r) : Matrix (Fin d) (Fin d) R := Matrix.of fun a b => x (.inr (.inl (k,a,b)))
def vectorAt (i : Fin d) := x (.inr (.inr i))
noncomputable def evRep := eval₂Hom (Int.castRingHom R) x

theorem eval_identity (i j : Fin r) (a b : Fin d) :
    valueAt x (repIdentity i j a b) =
      (∑ k, constants x k i j * matrices x k a b) -
        (matrices x i * matrices x j - matrices x j * matrices x i) a b := by
  change evRep x (poly id (repIdentity i j a b)) = _
  simp only [repIdentity,poly,map_sub,ev_sum,map_mul,Matrix.sub_apply,Matrix.mul_apply]
  simp only [evRep,eval₂Hom_X',constants,matrices,Matrix.of_apply,repB,repM,poly]

theorem eval_action (w : Fin r → SyntaxPoly (RepVar r d)) (a : Fin d) :
    valueAt x (repAction w a) =
      ((∑ k, vec (evRep x) w k • matrices x k) *ᵥ vectorAt x) a := by
  change evRep x (poly id (repAction w a)) = _
  simp only [repAction,ev_sum,poly,map_mul,Matrix.mulVec,dotProduct,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul]
  simp only [evRep,vec,eval₂Hom_X',matrices,Matrix.of_apply,vectorAt,repM,repV,poly]

end Q473Plus.Lie.Grid.Model
