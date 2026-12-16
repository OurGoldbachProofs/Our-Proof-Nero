import Q484.Height.MilneLevel
import Q484.Height.RootReduction

namespace Q484.Height

variable {A L : Type} [AddCommGroup A] [Field L] (l : Nat.Primes)

def milneTwist (L : Type) [Field L] (l : Nat.Primes) :
    AddSubgroup (ℕ → Additive Lˣ) where
  carrier := {v | l.val • v 0 = 0 ∧ ∀ n, l.val • v (n+1) = v n}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    constructor
    · exact (smul_add l.val (x 0) (y 0)).trans ((congrArg₂ (· + ·) hx.1 hy.1).trans (zero_add _))
    · intro n
      exact (smul_add l.val (x (n+1)) (y (n+1))).trans (congrArg₂ (· + ·) (hx.2 n) (hy.2 n))
  neg_mem' := by
    intro x hx
    exact ⟨by simp [hx.1], fun n => by simp [hx.2 n]⟩

variable (x : adelicTate (Fin 2) A)
    (e : ∀ n : ℕ, killedBy (l.val ^ (n+1)) A →+
      (killedBy (l.val ^ (n+1)) A →+ killedBy (l.val ^ (n+1)) (Additive Lˣ)))
    (transition : ∀ n u v, (e (n+1) u v).val.toMul ^ l.val =
      (e n (milneDown l n u) (milneDown l n v)).val.toMul)

def milneTowerValue : milneTwist L l :=
  ⟨fun n => (e n (milnePoint l x n 0) (milnePoint l x n 1)).val, by
    constructor
    · have h := (e 0 (milnePoint l x 0 0) (milnePoint l x 0 1)).property
      have aux (u : Additive Lˣ) (hu : l.val ^ (0+1) • u = 0) : l.val • u = 0 := by
        rw [pow_one] at hu
        exact hu
      exact aux (e 0 (milnePoint l x 0 0) (milnePoint l x 0 1)).val h
    · intro n
      have h := transition n (milnePoint l x (n+1) 0) (milnePoint l x (n+1) 1)
      rw [milneDown_point, milneDown_point] at h
      exact congrArg Additive.ofMul h⟩

section Root
variable (F : Type) [Field F] [IsAlgClosed F] [Algebra F ℂ]

noncomputable def milneTowerRoot (l : Nat.Primes) : milneTwist F l :=
  ⟨fun n => Additive.ofMul
      (canonicalRoot F (l.val ^ (n+1)) (pow_ne_zero _ l.property.ne_zero)), by
    constructor
    · have h := (canonicalRoot_primitive F (l.val ^ (0+1))
        (pow_ne_zero _ l.property.ne_zero)).pow_eq_one
      have aux (u : Fˣ) (hu : u ^ (l.val ^ (0+1)) = 1) : u ^ l.val = 1 := by
        rw [pow_one] at hu
        exact hu
      exact congrArg Additive.ofMul (aux _ h)
    · intro n
      have h := canonicalRoot_reduce F (l.val ^ (n+1+1)) (pow_ne_zero _ l.property.ne_zero)
        (l.val ^ (n+1)) (pow_ne_zero _ l.property.ne_zero) (pow_dvd_pow _ (Nat.le_succ _))
      have hd : l.val ^ (n+1+1) / l.val ^ (n+1) = l.val := by
        rw [pow_succ l.val (n+1), Nat.mul_div_cancel_left _ (pow_pos l.property.pos _)]
      rw [hd] at h
      exact congrArg Additive.ofMul h⟩

end Root

theorem milneTowerValue_project [IsAlgClosed L] [Algebra L ℂ]
    (w : killedBy l.val A →+ (killedBy l.val A →+ killedBy l.val (Additive Lˣ)))
    (base : ∀ a b, (w a b).val = (e 0 (milneFirst l a) (milneFirst l b)).val)
    (m : ℤ) (comparison : milneTowerValue l x e transition = m • milneTowerRoot L l) :
    ∀ a b : killedBy l.val A, a.val = x.val l 0 0 → b.val = x.val l 0 1 →
      algebraMap L ℂ ((w a b).val.toMul : L) =
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / l.val) := by
  intro a b ha hb
  have h := congrArg (fun t : milneTwist L l => (t.val 0).toMul) comparison
  change (e 0 (milnePoint l x 0 0) (milnePoint l x 0 1)).val.toMul =
    canonicalRoot L (l.val ^ (0+1)) (pow_ne_zero _ l.property.ne_zero) ^ m at h
  rw [base, show milneFirst l a = milnePoint l x 0 0 from Subtype.ext ha,
    show milneFirst l b = milnePoint l x 0 1 from Subtype.ext hb, h,
    Units.val_zpow_eq_zpow_val, map_zpow₀, canonicalRoot_spec, pow_one, ← Complex.exp_int_mul]
  congr 1
  ring

end Q484.Height
