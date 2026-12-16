import Q484.Height.BernardiRationalOrder

namespace Q484.Height
open IsLocalRing

local instance bernardiPrime (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

/-- A rational Weierstrass equation equipped with local models and the
usual nonsingular reduction condition. -/
structure BernardiModel {G : Type*} [AddCommGroup G]
    (W : WeierstrassCurve.Affine ℚ) (x y : G → ℚ) where
  R : Nat.Primes → Type
  [ring : ∀ p, CommRing (R p)]
  [localRing : ∀ p, IsLocalRing (R p)]
  model : ∀ p, WeierstrassCurve.Affine (R p)
  j : ∀ p, R p →+* ℚ
  baseChange : ∀ p, (model p).map (j p) = W
  nonneg : ∀ p r, 0 ≤ bernardiVal p.val (j p r)
  units : ∀ p r, IsUnit r → bernardiVal p.val (j p r) = 0
  smooth : ∀ p A, A ≠ 0 → 0 ≤ bernardiVal p.val (x A) →
    ∃ a b : R p, j p a = x A ∧ j p b = y A ∧
      ((model p).map (residue (R p))).Nonsingular (residue (R p) a) (residue (R p) b)

attribute [instance] BernardiModel.ring BernardiModel.localRing

theorem BernardiModel.order {G : Type*} [AddCommGroup G]
    {W : WeierstrassCurve.Affine ℚ} {x y : G → ℚ}
    (M : BernardiModel W x y) (d : G → ℕ)
    (hd : ∀ A, A ≠ 0 → 0 < d A) (den : ∀ A, A ≠ 0 → (x A).den = (d A)^2)
    (A B : G) (ha : A ≠ 0) (hb : B ≠ 0) (hab : A ≠ B) (hn : A ≠ -B)
    (P : W.Equation (x A) (y A)) (Q : W.Equation (x B) (y B)) (hne : x A ≠ x B)
    (hp : x (A+B) = W.addX (x A) (x B) (W.slope (x A) (x B) (y A) (y B)))
    (hm : x (A-B) = W.addX (x A) (x B) (W.slope (x A) (x B) (y A) (W.negY (x B) (y B))))
    (p : ℕ) (h : p.Prime) :
    padicValRat p (x B-x A) = padicValRat p (d (A+B) : ℚ) + padicValRat p (d (A-B) : ℚ) -
      (2*padicValRat p (d A : ℚ) + 2*padicValRat p (d B : ℚ)) := by
  let l : Nat.Primes := ⟨p,h⟩
  letI : Fact p.Prime := ⟨h⟩
  have plus : A+B ≠ 0 := fun e => hn (eq_neg_of_add_eq_zero_left e)
  have minus := sub_ne_zero.mpr hab
  have neg := (bernardiVal p).map_neg (x A-x B)
  rw [neg_sub,bernardiVal_eq p _ (sub_ne_zero.mpr hne.symm),
    bernardiVal_eq p _ (sub_ne_zero.mpr hne)] at neg
  rw [WithTop.coe_eq_coe.mp neg]
  refine bernardi_rational_order p (M.model l) (M.j l) (M.nonneg l) (M.units l)
    (y := y A) (w := y B) ?_ ?_ hne ?_ (hd _ plus) (hd _ minus) (hd A ha) (hd B hb)
    (den A ha) (den B hb) ?_ ?_
  · rwa [M.baseChange]
  · rwa [M.baseChange]
  · intro hx hu
    obtain ⟨a,b,ea,_,smooth⟩ := M.smooth l A ha hx
    obtain ⟨c,_,ec,_,_⟩ := M.smooth l B hb hu
    exact ⟨a,b,c,ea,ec,smooth⟩
  · rw [M.baseChange,← hp]; exact den _ plus
  · rw [M.baseChange,← hm]; exact den _ minus

end Q484.Height
