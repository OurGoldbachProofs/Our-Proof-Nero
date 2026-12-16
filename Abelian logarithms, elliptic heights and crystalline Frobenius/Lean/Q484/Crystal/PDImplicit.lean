import Q484.Crystal.PDTaylor

namespace Q484.Crystal
variable {T : Type*} [CommRing T] {J : Ideal T}

theorem pdNilIdeal (k : DividedPowers J) {p a : ℕ} (hp : p.Prime)
    (ha : (p : T)^a = 0) (t : T) (ht : t ∈ J) : IsNilpotent t :=
  ⟨p^a,pd_nilpotent k ht ha (Nat.dvd_factorial (pow_pos hp.pos a) le_rfl)⟩

theorem pdImplicit (nil : ∀ z ∈ J, IsNilpotent z)
    (F D : T → T) (base : F 0 ∈ J) (unit : ∀ t ∈ J, IsUnit (D t))
    (expansion : ∀ t s : T, ∃ q : T, F (t+s) = F t + D t * s + s^2*q) :
    ∃ t ∈ J, F t = 0 := by
  suffices aux : ∀ n : ℕ, ∀ t ∈ J, F t ∈ J → F t ^ (n+1) = 0 → ∃ z ∈ J, F z = 0 by
    obtain ⟨n,hn⟩ := nil _ base
    exact aux n 0 J.zero_mem base (by rw [pow_succ,hn,zero_mul])
  intro n
  induction n with
  | zero =>
    intro t ht _ he
    exact ⟨t,ht,by simpa using he⟩
  | succ n ih =>
    intro t ht hm he
    have hu := unit t ht
    let s := -(↑hu.unit⁻¹ : T) * F t
    have hs : s ∈ J := J.mul_mem_left _ hm
    obtain ⟨q,hq⟩ := expansion t s
    have hz : F t + D t * s = 0 := by
      unfold s
      rw [← mul_assoc,mul_neg,hu.mul_val_inv]
      ring
    rw [hz,zero_add] at hq
    apply ih (t+s) (J.add_mem ht hs)
    · rw [hq,pow_two]
      exact J.mul_mem_right _ (J.mul_mem_left _ hs)
    · have hs' : s ^ (n+1+1) = 0 := by
        unfold s
        rw [mul_pow,he,mul_zero]
      rw [hq,mul_pow,← pow_mul,pow_eq_zero_of_le (show n+1+1 ≤ 2*(n+1) by omega) hs',
        zero_mul]

theorem pdImplicitY (nil : ∀ z ∈ J, IsNilpotent z) (W : WeierstrassCurve.Affine T)
    {b c x : T} (eq : W.Equation b c) (mx : x ∈ J)
    (hy : IsUnit (2*c + W.a₁*b + W.a₃)) :
    ∃ y ∈ J, W.Equation (b+x) (c+y) := by
  simp only [WeierstrassCurve.Affine.equation_iff'] at eq ⊢
  apply pdImplicit nil _ (fun y => 2*(c+y) + W.a₁*(b+x) + W.a₃)
  · have m := J.mul_mem_left (W.a₁*c - (3*b^2 + 3*b*x + x^2 + W.a₂*(2*b+x) + W.a₄)) mx
    convert m using 1
    linear_combination eq
  · intro y my
    have hn := nil _ (J.add_mem (J.mul_mem_left 2 my) (J.mul_mem_left W.a₁ mx))
    convert hn.isUnit_add_left_of_commute hy (Commute.all _ _) using 1
    ring
  · intro t s
    exact ⟨1,by ring⟩

theorem pdImplicitX (nil : ∀ z ∈ J, IsNilpotent z) (W : WeierstrassCurve.Affine T)
    {b c y : T} (eq : W.Equation b c) (my : y ∈ J)
    (hx : IsUnit (W.a₁*c - (3*b^2 + 2*W.a₂*b + W.a₄))) :
    ∃ x ∈ J, W.Equation (b+x) (c+y) := by
  simp only [WeierstrassCurve.Affine.equation_iff'] at eq ⊢
  apply pdImplicit nil _ (fun x => W.a₁*(c+y) - (3*(b+x)^2 + 2*W.a₂*(b+x) + W.a₄))
  · have m := J.mul_mem_left (2*c+y+W.a₁*b+W.a₃) my
    convert m using 1
    linear_combination eq
  · intro x mx
    have hn := nil _ (J.sub_mem (J.mul_mem_left W.a₁ my)
      (J.mul_mem_left (6*b+3*x+2*W.a₂) mx))
    convert hn.isUnit_add_left_of_commute hx (Commute.all _ _) using 1
    ring
  · intro t s
    exact ⟨-(3*(b+t)+s+W.a₂),by ring⟩

end Q484.Crystal
