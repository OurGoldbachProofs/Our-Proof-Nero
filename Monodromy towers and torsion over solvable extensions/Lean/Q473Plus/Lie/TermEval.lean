import Q473Plus.Lie.TermHensel

namespace Q473Plus.Lie.Greenberg.TermEval
open Term Q473Plus.Cad.Skolem
noncomputable section

variable {V : Type} [CommRing V]

def divide (a b : V) : V := by
  classical
  exact if h : ∃ c, a * c = b then h.choose else 0

theorem divide_spec (a b c : V) (h : a * c = b) : a * divide a b = b := by
  have p : ∃ z, a * z = b := ⟨c,h⟩
  rw [divide, dif_pos p]
  exact p.choose_spec

def pick (cs : List V) (x : V) : V := by
  classical
  exact if h : ∃ y, (MonicSyntax.poly cs).eval y = 0 ∧ ¬ IsUnit (y-x)
    then h.choose else 0

variable (s : V) (v : ℕ → V)

def interp : Term → V × List V
  | .zero => (0,[])
  | .one => (1,[])
  | .scale => (s,[])
  | .var i => (v i,[])
  | .plus a b => ((interp a).1 + (interp b).1,[])
  | .times a b => ((interp a).1 * (interp b).1,[])
  | .neg a => (-(interp a).1,[])
  | .quo a b => (divide (interp a).1 (interp b).1,[])
  | .cons a t => (0,(interp a).1 :: (interp t).2)
  | .root cs x => (pick (interp cs).2 (interp x).1,[])

def eval (a : Term) : V := (interp s v a).1

@[simp] theorem eval_zero : eval s v zero = 0 := rfl
@[simp] theorem eval_one : eval s v one = 1 := rfl
@[simp] theorem eval_scale : eval s v scale = s := rfl
@[simp] theorem eval_var (i : ℕ) : eval s v (var i) = v i := rfl
@[simp] theorem eval_plus (a b : Term) : eval s v (plus a b) = eval s v a + eval s v b := rfl
@[simp] theorem eval_times (a b : Term) : eval s v (times a b) = eval s v a * eval s v b := rfl
@[simp] theorem eval_neg (a : Term) : eval s v (neg a) = -eval s v a := rfl
theorem eval_quo (a b : Term) :
    eval s v (quo a b) = divide (eval s v a) (eval s v b) := rfl

theorem eval_root (cs : List Term) (x : Term) :
    eval s v (root (cs.foldr Term.cons zero) x) = pick (cs.map (eval s v)) (eval s v x) := by
  have he : (interp s v (cs.foldr Term.cons zero)).2 = cs.map (eval s v) := by
    induction cs with
    | nil => rfl
    | cons a t ih =>
      change eval s v a :: (interp s v (t.foldr Term.cons zero)).2 = eval s v a :: _
      rw [ih]
  rw [← he]
  rfl

theorem unit_iff (a : Term) :
    eval s v (times a (quo a one)) = eval s v one ↔ IsUnit (eval s v a) := by
  rw [eval_times, eval_quo, eval_one, isUnit_iff_dvd_one]
  exact ⟨fun h => ⟨_,h.symm⟩,fun ⟨c,h⟩ => divide_spec _ _ c h.symm⟩

variable [IsDomain V] [ValuationRing V]

theorem laws : TermLaws (fun a b => eval s v a = eval s v b) where
  equiv := ⟨fun _ => rfl,fun h => Eq.symm h,fun h k => Eq.trans h k⟩
  add := fun _ _ _ _ h k => congrArg₂ (· + ·) h k
  mul := fun _ _ _ _ h k => congrArg₂ (· * ·) h k
  negation := fun _ _ h => congrArg Neg.neg h
  add_assoc := fun a b c => _root_.add_assoc (eval s v a) (eval s v b) (eval s v c)
  zero_add := fun a => _root_.zero_add (eval s v a)
  neg_add := fun a => neg_add_cancel (eval s v a)
  mul_assoc := fun a b c => _root_.mul_assoc (eval s v a) (eval s v b) (eval s v c)
  mul_comm := fun a b => _root_.mul_comm (eval s v a) (eval s v b)
  one_mul := fun a => _root_.one_mul (eval s v a)
  distrib := fun a b c => mul_add (eval s v a) (eval s v b) (eval s v c)
  nonzero := one_ne_zero
  domain := fun a b h => mul_eq_zero.mp (show eval s v a * eval s v b = 0 from h)
  valuation := by
    intro a b
    obtain ⟨c,h | h⟩ := PreValuationRing.cond (eval s v a) (eval s v b)
    · exact Or.inl (divide_spec _ _ c h)
    · exact Or.inr (divide_spec _ _ c h)
  divide := fun a b c h => divide_spec (eval s v a) (eval s v b) (eval s v c) h

theorem laws_of_eq {w : Term × Term → Bool}
    (hw : ∀ a b, w (a,b) = true ↔ eval s v a = eval s v b) :
    TermLaws (fun a b => w (a,b) = true) := by
  have he : (fun a b => w (a,b) = true) = (fun a b => eval s v a = eval s v b) :=
    funext fun a => funext fun b => propext (hw a b)
  rw [he]
  exact laws s v

variable [HenselianLocalRing V]

theorem eval_root_spec (cs : List Term) (x : Term)
    (h : ¬ IsUnit ((MonicSyntax.poly (cs.map (eval s v))).eval (eval s v x)) ∧
      IsUnit ((MonicSyntax.poly (cs.map (eval s v))).derivative.eval (eval s v x))) :
    (MonicSyntax.poly (cs.map (eval s v))).eval (eval s v (root (cs.foldr Term.cons zero) x)) = 0 ∧
      ¬ IsUnit (eval s v (root (cs.foldr Term.cons zero) x) - eval s v x) := by
  have p : ∃ y, (MonicSyntax.poly (cs.map (eval s v))).eval y = 0 ∧
      ¬ IsUnit (y - eval s v x) := by
    obtain ⟨y,hy,hd⟩ := HenselianLocalRing.is_henselian
      (MonicSyntax.poly (cs.map (eval s v))) (MonicSyntax.monic _) (eval s v x)
      (by rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]; exact h.1) h.2
    exact ⟨y,hy,by rwa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hd⟩
  rw [eval_root, pick, dif_pos p]
  exact p.choose_spec

theorem eval_hs {w : Term × Term → Bool}
    (hw : ∀ a b, w (a,b) = true ↔ eval s v a = eval s v b) (cs : List Term) (x : Term) :
    Formula.eval w (hs cs x) = true :=
  (hs_iff (eval s v) hw (fun a => (hw _ _).trans (unit_iff s v a))
    (eval_zero s v) (eval_one s v) (eval_plus s v) (eval_times s v) (eval_neg s v) cs x).mpr
    (eval_root_spec s v cs x)

end
end Q473Plus.Lie.Greenberg.TermEval
