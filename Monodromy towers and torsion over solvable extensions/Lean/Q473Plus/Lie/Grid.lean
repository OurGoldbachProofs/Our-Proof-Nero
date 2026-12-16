import Q473Plus.Effect.ChartDegree

namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas MvPolynomial

variable {σ : Type}

noncomputable def poly (c : ℤ → ℤ) : Formula ℤ σ → MvPolynomial σ ℤ
  | .coeff a => C (c a)
  | .var i => X i
  | .add p q => poly c p + poly c q
  | .sub p q => poly c p - poly c q
  | .mul p q => poly c p * poly c q

def value (u : σ → ℤ) : Formula ℤ σ → ℤ
  | .coeff a => a
  | .var i => u i
  | .add p q => value u p + value u q
  | .sub p q => value u p - value u q
  | .mul p q => value u p * value u q

theorem value_eq (u : σ → ℤ) (p : Formula ℤ σ) :
    value u p = eval u (poly id p) := by
  induction p <;> simp_all [value, poly]

theorem poly_surjective : Function.Surjective (poly (σ := σ) id) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨.coeff a, by simp [poly]⟩
  | add p q hp hq =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact ⟨.add a b, by rw [poly]⟩
  | mul_X p i hp =>
    obtain ⟨a,rfl⟩ := hp
    exact ⟨.mul a (.var i), by simp [poly]⟩

theorem degree_bound (p : Formula ℤ σ) : (poly id p).totalDegree ≤ p.bound := by
  induction p with
  | coeff a => simp only [poly, Formula.bound, totalDegree_C, le_refl]
  | var i => simp [poly, Formula.bound]
  | add a b ha hb => exact (totalDegree_add _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact (totalDegree_mul _ _).trans (Nat.add_le_add ha hb)
  | sub a b ha hb =>
    have h : (-(poly id b)).totalDegree ≤ b.bound := by
      have hh := totalDegree_mul (C (-1 : ℤ)) (poly id b)
      simpa using hh.trans (by simpa using hb : (C (-1 : ℤ) : MvPolynomial σ ℤ).totalDegree +
          (poly id b).totalDegree ≤ b.bound)
    rw [poly, sub_eq_add_neg]
    exact (totalDegree_add _ _).trans (max_le_max ha h)

variable [Fintype σ] [DecidableEq σ] {r : ℕ}

def grid (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) : Finset (σ → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) (r : ℤ)

theorem hit_grid (p : MvPolynomial σ ℤ) (hp : p ≠ 0)
    (hd : p.totalDegree ≤ r) :
    ∃ u ∈ grid σ r, eval u p ≠ 0 := by
  by_contra! h
  apply hp
  apply eq_zero_of_eval_zero_at_prod_finset p (fun _ => Finset.Icc (0 : ℤ) (r : ℤ))
  · intro i
    have hc : (Finset.Icc (0 : ℤ) (r : ℤ)).card = r + 1 := by simp [Int.card_Icc]
    rw [hc]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans hd)
  · intro u hu
    exact h u (Fintype.mem_piFinset.mpr hu)

def eqB (a b : Formula ℤ σ) : Bool :=
  decide (∀ u ∈ grid σ (a.sub b).bound, value u (a.sub b) = 0)

theorem eqB_iff (a b : Formula ℤ σ) :
    eqB a b = true ↔ poly id a = poly id b := by
  rw [eqB, decide_eq_true_eq, ← sub_eq_zero]
  change _ ↔ poly id (a.sub b) = 0
  constructor
  · intro h
    by_contra hn
    obtain ⟨u,hu,hnz⟩ := hit_grid _ hn (degree_bound _)
    exact hnz ((value_eq u _).symm.trans (h u hu))
  · intro h u _
    rw [value_eq, h, map_zero]

end Q473Plus.Lie.Grid

