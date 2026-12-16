import Q473Plus.Lie.TermClauses
import Q473Plus.Lie.Grid
namespace Q473Plus.Lie.Greenberg
open Term MvPolynomial Q473Plus.Cad.Skolem

abbrev SyntaxPoly (σ : Type) := Q473Plus.Effect.Atlas.Formula ℤ σ
def numTerm : ℕ → Term
  | 0 => zero
  | n+1 => plus (numTerm n) one
def intTerm : ℤ → Term
  | .ofNat n => numTerm n
  | .negSucc n => neg (numTerm (n+1))
def powTerm (a : Term) : ℕ → Term
  | 0 => one
  | n+1 => times (powTerm a n) a

variable {σ : Type}
def polyTerm (x : σ → Term) : SyntaxPoly σ → Term
  | .coeff a => intTerm a
  | .var i => x i
  | .add a b => plus (polyTerm x a) (polyTerm x b)
  | .sub a b => plus (polyTerm x a) (neg (polyTerm x b))
  | .mul a b => times (polyTerm x a) (polyTerm x b)

structure Reads {V : Type} [CommRing V] (v : Term × Term → Bool) (f : Term → V) : Prop where
  eq : ∀ a b, v (a,b) = true ↔ f a = f b
  dvd : ∀ a b, v (times a (quo a b),b) = true ↔ f a ∣ f b
  hz : f zero = 0
  ho : f one = 1
  ha : ∀ a b, f (plus a b) = f a + f b
  hm : ∀ a b, f (times a b) = f a * f b
  hn : ∀ a, f (neg a) = -f a

namespace Reads
variable {V : Type} [CommRing V] {v : Term × Term → Bool} {f : Term → V} (h : Reads v f)
include h

theorem number (n : ℕ) : f (numTerm n) = (n : V) := by
  induction n with
  | zero => simp [numTerm,h.hz]
  | succ n ih => rw [numTerm,h.ha,h.ho,ih,Nat.cast_succ]

theorem integer (z : ℤ) : f (intTerm z) = (z : V) := by
  cases z with
  | ofNat n => simp [intTerm,h.number]
  | negSucc n => simp [intTerm,h.hn,h.number]

theorem power (a : Term) (n : ℕ) : f (powTerm a n) = (f a)^n := by
  induction n with
  | zero => simp [powTerm,h.ho]
  | succ n ih => rw [powTerm,h.hm,ih,pow_succ]

theorem polynomial (x : σ → Term) (P : SyntaxPoly σ) :
    f (polyTerm x P) = eval₂Hom (Int.castRingHom V) (f ∘ x) (Grid.poly id P) := by
  induction P <;> simp_all only [polyTerm,Grid.poly,h.ha,h.hm,h.hn,h.integer,
    map_add,map_mul,map_neg,eval₂Hom_C,eval₂Hom_X',Function.comp_apply,id_eq,
    sub_eq_add_neg] <;> rfl

omit h in
theorem model (a : TermLaws (relOf v)) : Reads v a.mk :=
  ⟨fun x y => (a.eq x y).symm,fun x y => (a.dvd x y).symm,rfl,rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
end Reads
end Q473Plus.Lie.Greenberg
