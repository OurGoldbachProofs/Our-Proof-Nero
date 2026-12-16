import Q473Plus.Lie.TermPolynomial
import Q473Plus.Lie.TermHensel
import Q473Plus.Cad.SkolemEnum
namespace Q473Plus.Lie.Greenberg
open Term Q473Plus.Cad.Skolem MvPolynomial
variable {σ : Type} [Fintype σ] [Encodable σ]

def origin (i : σ) := var (Encodable.encode i)

def indices (σ : Type) [Fintype σ] [Encodable σ] : List σ :=
  letI : LinearOrder σ := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  Finset.univ.sort (· ≤ ·)

theorem indices_mem (i : σ) : i ∈ indices σ := by
  letI : LinearOrder σ := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  simp [indices]

def obstruction (F : List (SyntaxPoly σ)) (k : ℕ) (y : σ → Term) : Clause :=
  .conj (.neg (equals scale zero))
    (.conj (.neg (divides scale one))
    (.conj (.neg (divides (powTerm scale (k+2)) (numTerm (k+1))))
    (.conj (clauses (F.map fun P => divides (powTerm scale k) (polyTerm origin P)))
      (.neg (.conj (clauses ((indices σ).map fun i : σ =>
          divides scale (plus (y i) (neg (origin i)))))
        (clauses (F.map fun P => equals (polyTerm y P) zero)))))))

def system (F : List (SyntaxPoly σ)) (k : ℕ) : Input σ → Clause
  | (a,b,c,d,cs,y) => .conj (ringClause a b c d) (.conj (hs cs a) (obstruction F k y))

variable {V : Type} [CommRing V] {v : Term × Term → Bool} {f : Term → V}

noncomputable def valueAt (x : σ → V) (P : SyntaxPoly σ) :=
  eval₂Hom (Int.castRingHom V) x (Grid.poly id P)

theorem obstruction_iff (h : Reads v f) (F : List (SyntaxPoly σ)) (k : ℕ) (y : σ → Term) :
    Formula.eval v (obstruction F k y) = true ↔
      f scale ≠ 0 ∧ ¬ IsUnit (f scale) ∧ ¬ (f scale)^(k+2) ∣ ((k+1 : ℕ) : V) ∧
      (∀ P ∈ F, (f scale)^k ∣ valueAt (f ∘ origin) P) ∧
      ¬ ((∀ i, f scale ∣ f (y i) - f (origin i)) ∧
          ∀ P ∈ F, valueAt (f ∘ y) P = 0) := by
  have hd (a b : Term) : Formula.eval v (divides a b) = true ↔ f a ∣ f b := h.dvd a b
  have he (a b : Term) : Formula.eval v (equals a b) = true ↔ f a = f b := h.eq a b
  simp only [obstruction,Formula.eval_conj,Formula.eval_neg,clauses_iff,
    List.forall_mem_map,indices_mem,true_implies,hd,he,
    h.power,h.number,h.polynomial,h.hz,h.ho,h.ha,h.hn,isUnit_iff_dvd_one,
    sub_eq_add_neg,valueAt,ne_eq]
end Q473Plus.Lie.Greenberg
