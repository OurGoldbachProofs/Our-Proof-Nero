import Q484.Height.BettiCompare
import Q484.Height.WeierstrassAdele

namespace Q484.Height

variable {A L : Type} [AddCommGroup A] [Field L] (l : Nat.Primes)

/-- Level n starts at order l^(n+1), as in adelicTate. -/
def milnePoint (x : adelicTate (Fin 2) A) (n : ℕ) (i : Fin 2) :
    killedBy (l.val ^ (n+1)) A :=
  ⟨x.val l n i, adelicTate_killed x l n i⟩

def milneDown (n : ℕ) (x : killedBy (l.val ^ (n+1+1)) A) :
    killedBy (l.val ^ (n+1)) A :=
  ⟨l.val • x.val, by
    change l.val ^ (n+1) • (l.val • x.val) = 0
    rw [← mul_smul, ← pow_succ]
    exact x.property⟩

theorem milneDown_point (x : adelicTate (Fin 2) A) (n : ℕ) (i : Fin 2) :
    milneDown l n (milnePoint l x (n+1) i) = milnePoint l x n i :=
  Subtype.ext ((x.property l i).2 n)

/-- Take the prime level from the same family. -/
def milneFirst (x : killedBy l.val A) : killedBy (l.val ^ (0+1)) A :=
  ⟨x.val, by rw [pow_one]; exact x.property⟩

variable (x : adelicTate (Fin 2) A) (ζ : ℕ → Lˣ)
  (e : ∀ n : ℕ, killedBy (l.val ^ (n+1)) A →+
    (killedBy (l.val ^ (n+1)) A →+ killedBy (l.val ^ (n+1)) (Additive Lˣ)))
  (roots : ∀ n, ζ (n+1) ^ l.val = ζ n)
  (transition : ∀ n u v, (e (n+1) u v).val.toMul ^ l.val =
    (e n (milneDown l n u) (milneDown l n v)).val.toMul)

include roots transition in
theorem milne_descend (m : ℤ) (n : ℕ)
    (high : (e n (milnePoint l x n 0) (milnePoint l x n 1)).val.toMul = ζ n ^ m) :
    (e 0 (milnePoint l x 0 0) (milnePoint l x 0 1)).val.toMul = ζ 0 ^ m := by
  induction n with
  | zero => exact high
  | succ n ih =>
    apply ih
    have h := congrArg (fun a : Lˣ => a ^ l.val) high
    change (e (n+1) (milnePoint l x (n+1) 0) (milnePoint l x (n+1) 1)).val.toMul ^ l.val = (ζ (n+1) ^ m) ^ l.val at h
    rw [transition, milneDown_point, milneDown_point, ← zpow_natCast,
      ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast, roots] at h
    exact h

/- The comparison on the Tate module gives the formula at arbitrary
positive depth. Only one higher component is used, and the power
transition on the finite Weil pairings is a separate input. -/
include roots transition in
theorem milne_level [Fact l.val.Prime] (m : ℤ) (hz : IsPrimitiveRoot (ζ 0) l.val)
    (π : ℤ × ℤ →+ killedBy l.val A)
    (fst : (π (1,0)).val = x.val l 0 0) (snd : (π (0,1)).val = x.val l 0 1)
    (w : killedBy l.val A →+ (killedBy l.val A →+ killedBy l.val (Additive Lˣ)))
    (base : ∀ a b, (w a b).val = (e 0 (milneFirst l a) (milneFirst l b)).val)
    (n : ℕ)
    (high : (e (n+1) (milnePoint l x (n+1) 0)
      (milnePoint l x (n+1) 1)).val.toMul = ζ (n+1) ^ m) :
    (w (π (1,0)) (π (0,1))).val.toMul = ζ 0 ^ m ∧
    bettiRoot l.val (ζ 0) hz (w (π (1,0)) (π (0,1))) = (m : ZMod l.val) := by
  have ha : milneFirst l (π (1,0)) = milnePoint l x 0 0 := Subtype.ext fst
  have hb : milneFirst l (π (0,1)) = milnePoint l x 0 1 := Subtype.ext snd
  have hc : (w (π (1,0)) (π (0,1))).val.toMul = ζ 0 ^ m := by
    rw [base, ha, hb]
    exact milne_descend l x ζ e roots transition m (n+1) high
  exact ⟨hc, bettiRoot_zpow l.val (ζ 0) hz _ _ hc⟩

end Q484.Height

