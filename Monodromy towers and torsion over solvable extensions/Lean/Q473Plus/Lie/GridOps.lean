import Q473Plus.Lie.Grid
import Q473Plus.Lie.RawOps

deriving instance Encodable for Q473Plus.Effect.Atlas.Formula

namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Q473Plus.Lie.Greenberg MvPolynomial

variable {σ : Type}

noncomputable def univPoly (a : Formula ℤ (Option σ)) :
    Polynomial (MvPolynomial σ ℤ) := optionEquivLeft ℤ σ (poly id a)

theorem poly_lift (a : Formula ℤ σ) :
    poly id a.lift = rename some (poly id a) := by
  induction a <;> simp_all [Formula.lift, poly]

theorem univPoly_lift (a : Formula ℤ σ) :
    univPoly a.lift = Polynomial.C (poly id a) := by
  unfold univPoly
  induction a <;> simp_all [Formula.lift, poly]

theorem univPoly_X :
    univPoly (.var (none : Option σ)) = Polynomial.X := by
  simp [univPoly, poly]

theorem univPoly_eval (a : Formula ℤ (Option σ)) (u : σ → ℤ) (x : ℤ) :
    value (fun i => i.elim x u) a =
      Polynomial.eval x (Polynomial.map (eval u) (univPoly a)) := by
  rw [value_eq]
  exact optionEquivLeft_elim_eval ℤ σ u x _

variable [Fintype σ] [DecidableEq σ]

def ops (σ : Type) [Fintype σ] [DecidableEq σ] : RawOps (Formula ℤ σ) where
  zero := .coeff 0
  nat n := .coeff n
  add := Formula.add
  mul := Formula.mul
  eqB := eqB

theorem ops_models : (ops σ).Models (poly id) where
  onto := poly_surjective
  zero := by simp [ops, poly]
  nat := by intro n; simp [ops, poly]
  add := by intro a b; simp [ops, poly]
  mul := by intro a b; simp [ops, poly]
  eqB := eqB_iff

theorem option_models : (ops (Option σ)).Models univPoly where
  onto := (optionEquivLeft ℤ σ).surjective.comp poly_surjective
  zero := by simp [univPoly, ops, poly]
  nat := by intro n; simp [univPoly, ops, poly]
  add := by intro a b; simp [univPoly, ops, poly]
  mul := by intro a b; simp [univPoly, ops, poly]
  eqB := by
    intro a b
    exact (eqB_iff a b).trans (optionEquivLeft ℤ σ).injective.eq_iff.symm

end Q473Plus.Lie.Grid
