import Mathlib
namespace Q473Plus.Lie.Greenberg

inductive Term where
  | zero | one | scale | var (i : ℕ)
  | plus (x y : Term) | times (x y : Term) | neg (x : Term)
  | quo (x y : Term) | root (coeffs x : Term)
  | cons (x tail : Term)
  deriving DecidableEq, Encodable

open Term

structure TermLaws (e : Term → Term → Prop) : Prop where
  intro ::
  equiv : Equivalence e
  add : ∀ a b c d, e a c → e b d → e (plus a b) (plus c d)
  mul : ∀ a b c d, e a c → e b d → e (times a b) (times c d)
  negation : ∀ a b, e a b → e (neg a) (neg b)
  add_assoc : ∀ a b c, e (plus (plus a b) c) (plus a (plus b c))
  zero_add : ∀ a, e (plus zero a) a
  neg_add : ∀ a, e (plus (neg a) a) zero
  mul_assoc : ∀ a b c, e (times (times a b) c) (times a (times b c))
  mul_comm : ∀ a b, e (times a b) (times b a)
  one_mul : ∀ a, e (times one a) a
  distrib : ∀ a b c, e (times a (plus b c)) (plus (times a b) (times a c))
  nonzero : ¬ e one zero
  domain : ∀ a b, e (times a b) zero → e a zero ∨ e b zero
  valuation : ∀ a b, e (times a (quo a b)) b ∨ e (times b (quo b a)) a
  divide : ∀ a b c, e (times a c) b → e (times a (quo a b)) b

namespace TermLaws
variable {e : Term → Term → Prop} (h : TermLaws e)
def rel : Setoid Term := ⟨e,h.equiv⟩
def Model := Quotient h.rel
def mk (t : Term) : h.Model := Quotient.mk h.rel t
theorem eq (a b : Term) : h.mk a = h.mk b ↔ e a b :=
  ⟨fun p => Quotient.exact p,fun p => Quotient.sound p⟩
theorem surj : Function.Surjective h.mk := Quotient.mk_surjective

instance : Add h.Model := ⟨Quotient.map₂ plus (fun {_ _} ha {_ _} hb => h.add _ _ _ _ ha hb)⟩
instance : Mul h.Model := ⟨Quotient.map₂ times (fun {_ _} ha {_ _} hb => h.mul _ _ _ _ ha hb)⟩
instance : Neg h.Model := ⟨Quotient.map neg h.negation⟩
instance : Zero h.Model := ⟨h.mk zero⟩
instance : One h.Model := ⟨h.mk one⟩

instance : CommRing h.Model := CommRing.ofMinimalAxioms
  (by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact (h.eq _ _).mpr (h.add_assoc a b c))
  (by rintro ⟨a⟩; exact (h.eq _ _).mpr (h.zero_add a))
  (by rintro ⟨a⟩; exact (h.eq _ _).mpr (h.neg_add a))
  (by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact (h.eq _ _).mpr (h.mul_assoc a b c))
  (by rintro ⟨a⟩ ⟨b⟩; exact (h.eq _ _).mpr (h.mul_comm a b))
  (by rintro ⟨a⟩; exact (h.eq _ _).mpr (h.one_mul a))
  (by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact (h.eq _ _).mpr (h.distrib a b c))

instance : Nontrivial h.Model := nontrivial_of_ne (1 : h.Model) 0
  (fun p => h.nonzero ((h.eq one zero).mp p))
instance : NoZeroDivisors h.Model where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    rintro ⟨a⟩ ⟨b⟩ p
    exact (h.domain a b ((h.eq _ _).mp p)).imp (h.eq a zero).mpr (h.eq b zero).mpr
instance : IsDomain h.Model := NoZeroDivisors.to_isDomain _
instance : ValuationRing h.Model where
  cond' := by
    rintro ⟨a⟩ ⟨b⟩
    rcases h.valuation a b with hab | hba
    · exact ⟨h.mk (quo a b),Or.inl ((h.eq _ _).mpr hab)⟩
    · exact ⟨h.mk (quo b a),Or.inr ((h.eq _ _).mpr hba)⟩

theorem dvd (a b : Term) : h.mk a ∣ h.mk b ↔ e (times a (quo a b)) b := by
  constructor
  · rintro ⟨⟨c⟩,p⟩
    exact h.divide a b c ((h.eq _ _).mp p.symm)
  · exact fun p => ⟨h.mk (quo a b),((h.eq _ _).mpr p).symm⟩
end TermLaws
end Q473Plus.Lie.Greenberg
