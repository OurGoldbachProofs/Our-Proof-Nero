import Q473Plus.Surface.Sextic
import Q473Plus.Surface.Squares

namespace Q473Plus.Surface
open QuadraticAlgebra Q473Plus.Exact Q473Plus.Lie
variable {p q : ℕ} [Fact p.Prime]

theorem selected_lattices (hp : selectedPrime q p) (hq : 2 ≤ q) :
    ∃ (D : ℤ_[p]) (x : quadOrder D), IsUnit D ∧
      ∀ a L r : ℕ, 4*L ≤ r →
      let v := 1 + star (x^(2^a))
      IsUnit v.norm ∧
      (∀ h : ℕ, layer (matBracket ℤ_[p])
        (scaledF D ((p : ℤ_[p])^L) 1 x.re x.im (p : ℤ_[p]) r) h =
        scaledF D ((p : ℤ_[p])^L) 1 (x^(2^h)).re (x^(2^h)).im p (r*2^h)) ∧
      ∀ h : ℕ,
        ((surfaceProduct D ((p : ℤ_[p])^L) 1 (x^(2^h)).re (x^(2^h)).im v.re v.im).toAddSubgroup.map
          (fourScale p (r*2^h))).relIndex (surfaceP D ((p : ℤ_[p])^L) v.re v.im).toAddSubgroup =
          p^(4*r*2^h-6*L+(if h ≡ a [MOD q] then L else 0)) := by
  obtain ⟨D,hD,hd⟩ := quadChoose hp.1
  obtain ⟨x,hx,ho,red,hn⟩ := quadLift hq hp D hd
  have odd : Odd (2^q-1 : ℕ) := by
    have pos : 0 < (2 : ℕ)^(q-1) := by positivity
    have e : (2 : ℕ)^q = 2^(q-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ q)]
    exact ⟨2^(q-1)-1,by omega⟩
  have h2 : 2 < p := lt_of_lt_of_le (by decide) hp.1
  refine ⟨D,x,hD,?_⟩
  intro a L r hr
  dsimp only
  refine ⟨?_,?_,fun h => sextic_exponent hp.1 hd x q a h L r hq hr hx ho red hn odd⟩
  · apply isUnit_iff_norm_isUnit.mp
    rw [add_comm]
    apply root_plus_unit h2 odd
    rw [← star_pow,← pow_mul,mul_comm,pow_mul,← ho,pow_orderOf_eq_one,one_pow,star_one]
  · intro h
    have u := quadPowerUnits hp.1 hd hq x red hn
    exact square_layers h2 _ _ (one_dvd _) x hx (fun i => (u i).1)
      ⟨x.im,by simpa using (u 0).2,by simp⟩ r h

end Q473Plus.Surface
