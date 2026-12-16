import Q473Plus.Surface.Index

namespace Q473Plus.Surface
variable {p : ℕ} [Fact p.Prime]

theorem padic_quot_card (p n : ℕ) [Fact p.Prime] :
    Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])^n}) = p^n := by
  letI : NeZero (p^n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  rw [← PadicInt.ker_toZModPow]
  let e := RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective
    (PadicInt.toZModPow (p := p) n))
  exact (Nat.card_congr e.toEquiv).trans (by rw [Nat.card_eq_fintype_card,ZMod.card])

theorem local_index (D t c a b v w u z : ℤ_[p]) (i j : ℕ)
    (hn : a^2-D*b^2=1) (hu : IsUnit (u^2-D*z^2))
    (eu : u = a*v+D*b*w) (ez : z = b*v+a*w)
    (hi : (p : ℤ_[p])^i ∣ t^2) (hj : (p : ℤ_[p])^j ∣ t^2)
    (hx : (p : ℤ_[p])^i ∣ t*(-u*w-z*v)) (hy : (p : ℤ_[p])^j ∣ t*(-u*w-z*v))
    (hs : (p : ℤ_[p])^i ∣ t*c*(u*v+D*z*w))
    (hd : t*(-u*w-z*v) ∣ (p : ℤ_[p])^i ∨ t*c*(u*v+D*z*w) ∣ (p : ℤ_[p])^i)
    (he : t*(-u*w-z*v) ∣ (p : ℤ_[p])^j ∨ t^2 ∣ (p : ℤ_[p])^j) :
    Nat.card ((Fin 4 → ℤ_[p]) ⧸ surfaceProduct D t c a b v w) = p^(i+j) := by
  rw [pair_index _ (readout u z) _ _ (readout_surj D u z hu)
    (readout_kernel D t c a b v w u z hu eu ez)
    (readout_eq D t c a b v w u z _ _ hn hu eu ez hi hj hx hy hs hd he),
    padic_quot_card,padic_quot_card,pow_add]

end Q473Plus.Surface
