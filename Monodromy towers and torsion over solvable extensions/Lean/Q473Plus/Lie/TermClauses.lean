import Q473Plus.Lie.TermRing
import Q473Plus.Cad.SkolemFormula
namespace Q473Plus.Lie.Greenberg
open Q473Plus.Cad.Skolem Term

abbrev Clause := Formula (Term × Term)
def equals (x y : Term) : Clause := .atom (x,y)
def divides (x y : Term) : Clause := equals (times x (quo x y)) y
def clauses : List Clause → Clause
  | [] => .top
  | c::cs => .conj c (clauses cs)

theorem clauses_iff (v : Term × Term → Bool) (cs : List Clause) :
    Formula.eval v (clauses cs) = true ↔ ∀ c ∈ cs, Formula.eval v c = true := by
  induction cs with
  | nil => simp [clauses]
  | cons a cs ih => simp [clauses,ih]

def ringClause (a b c d : Term) : Clause := clauses [
  equals a a,
  .imp (equals a b) (equals b a),
  .imp (equals a b) (.imp (equals b c) (equals a c)),
  .imp (equals a c) (.imp (equals b d) (equals (plus a b) (plus c d))),
  .imp (equals a c) (.imp (equals b d) (equals (times a b) (times c d))),
  .imp (equals a b) (equals (neg a) (neg b)),
  equals (plus (plus a b) c) (plus a (plus b c)),
  equals (plus zero a) a,
  equals (plus (neg a) a) zero,
  equals (times (times a b) c) (times a (times b c)),
  equals (times a b) (times b a),
  equals (times one a) a,
  equals (times a (plus b c)) (plus (times a b) (times a c)),
  .neg (equals one zero),
  .imp (equals (times a b) zero) (.disj (equals a zero) (equals b zero)),
  .disj (divides a b) (divides b a),
  .imp (equals (times a c) b) (divides a b)]

def relOf (v : Term × Term → Bool) (a b : Term) := v (a,b) = true

theorem ringClause_iff (v : Term × Term → Bool) :
    (∀ a b c d, Formula.eval v (ringClause a b c d) = true) ↔ TermLaws (relOf v) := by
  simp only [ringClause,clauses,Formula.eval_conj,Formula.eval_top,Formula.eval_imp,
    Formula.eval_neg,Formula.eval_disj,divides,equals,Formula.eval_atom,and_true]
  constructor
  · intro h
    refine ⟨⟨fun a => (h a a a a).1, fun {a b} => (h a b a a).2.1,
      fun {a b c} => (h a b c a).2.2.1⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun a b c d => (h a b c d).2.2.2.1
    · exact fun a b c d => (h a b c d).2.2.2.2.1
    · exact fun a b => (h a b a a).2.2.2.2.2.1
    · exact fun a b c => (h a b c a).2.2.2.2.2.2.1
    · exact fun a => (h a a a a).2.2.2.2.2.2.2.1
    · exact fun a => (h a a a a).2.2.2.2.2.2.2.2.1
    · exact fun a b c => (h a b c a).2.2.2.2.2.2.2.2.2.1
    · exact fun a b => (h a b a a).2.2.2.2.2.2.2.2.2.2.1
    · exact fun a => (h a a a a).2.2.2.2.2.2.2.2.2.2.2.1
    · exact fun a b c => (h a b c a).2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact (h zero zero zero zero).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact fun a b => (h a b a a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact fun a b => (h a b a a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact fun a b c => (h a b c a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · intro h a b c d
    exact ⟨h.equiv.refl a,h.equiv.symm,h.equiv.trans,h.add a b c d,h.mul a b c d,
      h.negation a b,h.add_assoc a b c,h.zero_add a,h.neg_add a,h.mul_assoc a b c,
      h.mul_comm a b,h.one_mul a,h.distrib a b c,h.nonzero,h.domain a b,h.valuation a b,
      h.divide a b c⟩
end Q473Plus.Lie.Greenberg
