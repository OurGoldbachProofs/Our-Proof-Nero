import Q484.Height.BernardiAffine

namespace Q484.Height
open IsLocalRing

theorem bernardi_two_min {m a b : WithTop ℤ}
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : m ≤ a + b)
    (heq : 0 < m → 0 < a → 0 < b → m = a + b) :
    min m a + min m b = m := by
  rcases hm.eq_or_lt with h | h
  · rw [← h, min_eq_left ha, min_eq_left hb, zero_add]
  rcases ha.eq_or_lt with h' | h'
  · rw [← h', zero_add] at hle
    rw [← h', min_eq_right hm, min_eq_left hle, zero_add]
  rcases hb.eq_or_lt with h'' | h''
  · rw [← h'', add_zero] at hle
    rw [← h'', min_eq_right hm, min_eq_left hle, add_zero]
  have e := heq h h' h''
  have am : a ≤ m := by rw [e]; exact le_add_of_nonneg_right hb
  have bm : b ≤ m := by rw [e]; exact le_add_of_nonneg_left ha
  rw [min_eq_right am, min_eq_right bm, ← e]

theorem bernardi_two_max {m a b : ℤ}
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : m ≤ a + b)
    (heq : 0 < m → 0 < a → 0 < b → m = a + b) :
    max 0 (m-a) + max 0 (m-b) = m := by
  by_cases h : 0 < m ∧ 0 < a ∧ 0 < b
  · have := heq h.1 h.2.1 h.2.2
    omega
  · omega

/-- A zero numerator gives a slope with no pole. -/
noncomputable def bernardiPole (m : ℤ) (a : WithTop ℤ) : ℤ :=
  if h : a = ⊤ then 0 else max 0 (m - a.untop h)

@[simp] theorem bernardiPole_top (m : ℤ) : bernardiPole m ⊤ = 0 := by
  simp [bernardiPole]

@[simp] theorem bernardiPole_coe (m a : ℤ) :
    bernardiPole m a = max 0 (m-a) := by simp [bernardiPole]

theorem bernardiPole_min (m : ℤ) (a : WithTop ℤ) :
    min (m : WithTop ℤ) a = ((m - bernardiPole m a : ℤ) : WithTop ℤ) := by
  cases a using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    rw [bernardiPole_coe]
    rcases le_total m a with h | h
    · rw [min_eq_left (show (m : WithTop ℤ) ≤ a by exact_mod_cast h)]
      exact congrArg (fun t : ℤ => (t : WithTop ℤ)) (show m = m - max 0 (m-a) by omega)
    · rw [min_eq_right (show (a : WithTop ℤ) ≤ m by exact_mod_cast h)]
      exact congrArg (fun t : ℤ => (t : WithTop ℤ)) (show a = m - max 0 (m-a) by omega)

theorem bernardi_two_poles {m : ℤ} {a b : WithTop ℤ}
    (e : min (m : WithTop ℤ) a + min (m : WithTop ℤ) b = m) :
    bernardiPole m a + bernardiPole m b = m := by
  rw [bernardiPole_min, bernardiPole_min, ← WithTop.coe_add] at e
  have : m - bernardiPole m a + (m - bernardiPole m b) = m := by exact_mod_cast e
  omega

variable {R : Type*} [CommRing R] [IsLocalRing R]
    (W : WeierstrassCurve.Affine R) {x y u w : R}

theorem bernardiAffine_two_min (P : W.Equation x y) (Q : W.Equation u w)
    (smooth : (W.map (residue R)).Nonsingular (residue R x) (residue R y))
    (v : AddValuation R (WithTop ℤ)) (nonneg : ∀ r, 0 ≤ v r)
    (units : ∀ r, IsUnit r → v r = 0) :
    min (v (x-u)) (v (y-w)) + min (v (x-u)) (v (y+w+W.a₁*u+W.a₃)) = v (x-u) := by
  apply bernardi_two_min (nonneg _) (nonneg _) (nonneg _)
  · have fac := congrArg v (bernardiAffine_factor W P Q)
    rw [v.map_mul, v.map_mul] at fac
    rw [← fac]
    exact le_add_of_nonneg_right (nonneg _)
  intro hm ha hb
  have van : ∀ r, 0 < v r → residue R r = 0 := by
    intro r hr
    by_contra hn
    exact hr.ne' (units r ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn))
  have same := van _ hm
  have diff := van _ ha
  have sum := van _ hb
  rw [map_sub, sub_eq_zero] at same diff
  apply bernardiAffine_order W P Q smooth _ same v units
  simp only [map_add, map_mul, map_ofNat, same, diff] at sum ⊢
  linear_combination sum

theorem bernardiAffine_two_poles (P : W.Equation x y) (Q : W.Equation u w)
    (smooth : (W.map (residue R)).Nonsingular (residue R x) (residue R y))
    (v : AddValuation R (WithTop ℤ)) (nonneg : ∀ r, 0 ≤ v r)
    (units : ∀ r, IsUnit r → v r = 0) {m : ℤ} (hm : v (x-u) = m) :
    bernardiPole m (v (y-w)) + bernardiPole m (v (y+w+W.a₁*u+W.a₃)) = m := by
  apply bernardi_two_poles
  rw [← hm]
  exact bernardiAffine_two_min W P Q smooth v nonneg units

end Q484.Height
