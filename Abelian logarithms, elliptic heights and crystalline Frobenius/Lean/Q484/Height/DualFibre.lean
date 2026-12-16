import Q484.Height.MarkedDivision

namespace Q484.Height

variable {A T M Γ : Type} [AddCommGroup A] [AddCommGroup T] [AddCommGroup M]
  (N : ℕ) (P : A)

def dualLiftClass (q : A) (hq : N • q = P) : MarkedDivision N P :=
  Quotient.mk _ ⟨1,q,by rw [hq,one_smul]⟩

def dualPureClass (t : killedBy N A) : MarkedDivision N P :=
  Quotient.mk _ ⟨0,t.val,by rw [zero_smul]; exact t.property⟩

def addDivisionRep (a b : DivisionRep N P) : DivisionRep N P :=
  ⟨a.1 + b.1,a.2.val + b.2.val,by rw [smul_add,a.2.property,b.2.property,add_smul]⟩

theorem dualLift_add (q : A) (hq : N • q = P) (t : killedBy N A)
    (f : MarkedDivision N P → M)
    (add : ∀ a b : DivisionRep N P, f (Quotient.mk _ (addDivisionRep N P a b)) =
      f (Quotient.mk _ a) + f (Quotient.mk _ b)) :
    f (dualLiftClass N P (q + t.val) (by
      rw [smul_add,hq,show N • t.val = 0 from t.property,add_zero])) =
      f (dualLiftClass N P q hq) + f (dualPureClass N P t) := by
  let a : DivisionRep N P := ⟨1,q,by rw [hq,one_smul]⟩
  let b : DivisionRep N P := ⟨0,t.val,by rw [zero_smul]; exact t.property⟩
  have h := add a b
  refine Eq.trans (congrArg f ?_) h
  apply Quotient.sound
  refine ⟨0,?_,?_⟩
  · change (1 : ℤ) + 0 = 1 + 0 * N
    simp
  · change q + t.val = q + t.val + (0 : ℤ) • P
    simp

open scoped Classical in
noncomputable def fibreValue (pair : T →+ (MarkedDivision N P → M)) :
    T →+ (A → M) where
  toFun y q := if h : N • q = P then pair y (dualLiftClass N P q h) else 0
  map_zero' := by
    funext q
    split <;> simp
  map_add' y z := by
    funext q
    by_cases h : N • q = P <;> simp [h]

theorem fibreValue_apply (pair : T →+ (MarkedDivision N P → M))
    (y : T) (q : A) (hq : N • q = P) :
    fibreValue N P pair y q = pair y (dualLiftClass N P q hq) := by
  simp [fibreValue,hq]

theorem fibreValue_shift (pair : T →+ (MarkedDivision N P → M))
    (add : ∀ y, ∀ a b : DivisionRep N P, pair y (Quotient.mk _ (addDivisionRep N P a b)) =
      pair y (Quotient.mk _ a) + pair y (Quotient.mk _ b))
    (y : T) (q : A) (hq : N • q = P) (t : killedBy N A) :
    fibreValue N P pair y (q + t.val) =
      fibreValue N P pair y q + pair y (dualPureClass N P t) := by
  have h : N • (q + t.val) = P := by
    rw [smul_add,hq,show N • t.val = 0 from t.property,add_zero]
  rw [fibreValue_apply N P pair y _ h,fibreValue_apply N P pair y _ hq]
  exact dualLift_add N P q hq t (pair y) (add y)

variable [Group Γ] [DistribMulAction Γ A]

theorem fibreValue_invariant (pair : T →+ (MarkedDivision N P → M))
    (fixed : ∀ g : Γ, g • P = P) (g : Γ) (y y' : T)
    (inv : ∀ d, pair y' (markedTranslate N P fixed g d) = pair y d)
    (q : A) (hq : N • q = P) :
    fibreValue N P pair y' (g • q) = fibreValue N P pair y q := by
  have h : N • g • q = P := by rw [← smul_comm g N,hq,fixed]
  rw [fibreValue_apply N P pair y' _ h,fibreValue_apply N P pair y _ hq]
  exact inv (dualLiftClass N P q hq)

end Q484.Height
