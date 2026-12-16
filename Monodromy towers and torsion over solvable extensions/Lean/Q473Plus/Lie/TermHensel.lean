import Q473Plus.Lie.TermRing
import Q473Plus.Lie.MonicSyntax
import Q473Plus.Cad.SkolemFormula

namespace Q473Plus.Lie.Greenberg
open Term Q473Plus.Cad.Skolem

def hsValue (x : Term) : List Term → Term
  | [] => one
  | a :: l => plus a (times x (hsValue x l))

def hsDeriv (x : Term) : List Term → Term
  | [] => zero
  | _ :: l => plus (hsValue x l) (times x (hsDeriv x l))

def hsUnit (a : Term) : Formula (Term × Term) :=
  .atom (times a (quo a one), one)

def hs (cs : List Term) (x : Term) : Formula (Term × Term) :=
  let y := root (cs.foldr Term.cons zero) x
  .imp (.conj (.neg (hsUnit (hsValue x cs))) (hsUnit (hsDeriv x cs)))
    (.conj (.atom (hsValue y cs, zero)) (.neg (hsUnit (plus y (neg x)))))

theorem hs_iff {v : Term × Term → Bool} {R : Type} [CommRing R]
    (m : Term → R) (eq : ∀ a b, v (a,b) = true ↔ m a = m b)
    (unit : ∀ a, v (times a (quo a one), one) = true ↔ IsUnit (m a))
    (hz : m zero = 0) (ho : m one = 1)
    (ha : ∀ a b, m (plus a b) = m a + m b)
    (hm : ∀ a b, m (times a b) = m a * m b)
    (hn : ∀ a, m (neg a) = -m a) (cs : List Term) (x : Term) :
    Formula.eval v (hs cs x) = true ↔
      (¬ IsUnit ((MonicSyntax.poly (cs.map m)).eval (m x)) ∧
        IsUnit ((MonicSyntax.poly (cs.map m)).derivative.eval (m x)) →
        (MonicSyntax.poly (cs.map m)).eval (m (root (cs.foldr Term.cons zero) x)) = 0 ∧
        ¬ IsUnit (m (root (cs.foldr Term.cons zero) x) - m x)) := by
  have val (z : Term) (l : List Term) :
      m (hsValue z l) = (MonicSyntax.poly (l.map m)).eval (m z) := by
    induction l with
    | nil => simp [hsValue,ho,MonicSyntax.poly,MonicSyntax.horner]
    | cons a l ih =>
      rw [hsValue,ha,hm,ih]
      simp [MonicSyntax.poly,MonicSyntax.horner]
  have der (l : List Term) :
      m (hsDeriv x l) = (MonicSyntax.poly (l.map m)).derivative.eval (m x) := by
    induction l with
    | nil => simp [hsDeriv,hz,MonicSyntax.poly,MonicSyntax.horner]
    | cons a l ih =>
      rw [hsDeriv,ha,hm,ih,val]
      simp [MonicSyntax.poly,MonicSyntax.horner,Polynomial.derivative_mul]
  have hu (a : Term) : Formula.eval v (hsUnit a) = true ↔ IsUnit (m a) := unit a
  simp only [hs,Formula.eval_imp,Formula.eval_conj,Formula.eval_neg,hu,
    Formula.eval_atom,eq,val,der,ha,hn,hz,sub_eq_add_neg]

theorem hs_model {v : Term × Term → Bool} (h : TermLaws (fun a b => v (a,b) = true))
    (all : ∀ cs x, Formula.eval v (hs cs x) = true) : HenselianLocalRing h.Model where
  is_henselian := by
    intro f hf a ha hd
    obtain ⟨x,rfl⟩ := h.surj a
    have rep (l : List h.Model) : ∃ cs : List Term, cs.map h.mk = l := by
      induction l with
      | nil => exact ⟨[],rfl⟩
      | cons a l ih =>
        obtain ⟨b,rfl⟩ := h.surj a
        obtain ⟨cs,rfl⟩ := ih
        exact ⟨b :: cs,rfl⟩
    obtain ⟨cs,hcs⟩ := rep ((List.range f.natDegree).map f.coeff)
    have hu (a : Term) : v (times a (quo a one), one) = true ↔ IsUnit (h.mk a) := by
      rw [isUnit_iff_dvd_one]
      exact (h.dvd a one).symm
    have lift := (hs_iff (v := v) h.mk (fun a b => (h.eq a b).symm) hu rfl rfl
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) cs x).mp (all cs x)
    rw [hcs,MonicSyntax.of_monic f hf] at lift
    rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at ha
    obtain ⟨hr,hz⟩ := lift ⟨ha,hd⟩
    refine ⟨h.mk (root (cs.foldr Term.cons zero) x),hr,?_⟩
    rwa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]

end Q473Plus.Lie.Greenberg
