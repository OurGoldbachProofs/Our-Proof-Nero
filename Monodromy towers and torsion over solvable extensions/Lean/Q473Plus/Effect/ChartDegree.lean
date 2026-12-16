import Q473Plus.Effect.Formula
import Q473Plus.Effect.Atlas

namespace Q473Plus.Effect.Atlas.Formula

variable {R ι : Type}

def bound : Formula R ι → ℕ
  | .coeff _ => 0
  | .var _ => 1
  | .sub a b => max a.bound b.bound
  | .add a b => max a.bound b.bound
  | .mul a b => a.bound + b.bound

def maxDegree : List (Formula R ι) → ℕ
  | [] => 0
  | p :: ps => max p.bound (maxDegree ps)

def chart {n : ℕ} (one : R) (eqs : List (Formula R (Fin n))) (f : Formula R (Fin n)) :
    Chart := ⟨n + 1, maxDegree (close one eqs f)⟩

open MvPolynomial

variable {F : Type*} [Field F]

theorem degree_bound (c : R → F) (p : Formula R ι) : (poly c p).totalDegree ≤ p.bound := by
  induction p with
  | coeff a => simp [poly, bound]
  | var i => simp [poly, bound]
  | add a b ha hb => exact (totalDegree_add _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact (totalDegree_mul _ _).trans (Nat.add_le_add ha hb)
  | sub a b ha hb =>
    have h : (-(poly c b)).totalDegree ≤ b.bound := by
      have hh := totalDegree_mul (C (-1 : F)) (poly c b)
      simpa using hh.trans (by simpa using hb : (C (-1 : F) : MvPolynomial ι F).totalDegree +
          (poly c b).totalDegree ≤ b.bound)
    rw [poly, sub_eq_add_neg]
    exact (totalDegree_add _ _).trans (max_le_max ha h)

theorem maxDegree_bound (c : R → F) (ps : List (Formula R ι)) (p : Formula R ι)
    (hp : p ∈ ps) : (poly c p).totalDegree ≤ maxDegree ps := by
  induction ps with
  | nil => simp at hp
  | cons a ps ih =>
    rw [maxDegree]
    rcases List.mem_cons.mp hp with rfl | h
    · exact (degree_bound c _).trans (le_max_left _ _)
    · exact (ih h).trans (le_max_right _ _)

theorem chart_degree {n : ℕ} (c : R → F) (one : R) (hone : c one = 1)
    (eqs : List (Formula R (Fin n))) (f : Formula R (Fin n))
    (p : MvPolynomial (Option (Fin n)) F)
    (hp : p ∈ inverseChart (poly c '' {a | a ∈ eqs}) (poly c f)) :
    p.totalDegree ≤ (chart one eqs f).degree := by
  rw [← poly_close c one hone eqs f] at hp
  obtain ⟨a,ha,rfl⟩ := hp
  exact maxDegree_bound c _ a ha

end Q473Plus.Effect.Atlas.Formula
