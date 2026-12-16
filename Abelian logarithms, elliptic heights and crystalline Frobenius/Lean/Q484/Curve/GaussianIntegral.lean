import Q484.Curve.GaussianCoefficients

namespace Q484.Curve
noncomputable section
private abbrev Qbar := AlgebraicClosure ℚ

private theorem integer_of_integral_cast (x : ℚ) (hx : IsIntegral ℤ (x : Qbar)) :
    ∃ m : ℤ, (m : ℚ) = x := by
  have hi : IsIntegral ℤ x := by
    change IsIntegral ℤ (algebraMap ℚ Qbar x) at hx
    exact isIntegral_algebraMap_iff.mp hx
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨m,by simpa using hm⟩

private theorem half_coeff (a b n : ℤ) (h : a^2 + b^2 = 4*n) : 2 ∣ a := by
  have hs : ∀ r s : ZMod 4, r^2 + s^2 = 0 → 2*r = 0 := by decide
  have hm : (a : ZMod 4)^2 + (b : ZMod 4)^2 = 0 := by
    have he := congrArg (fun x : ℤ => (x : ZMod 4)) h
    simpa [show (4 : ZMod 4) = 0 by decide] using he
  have hd : (4 : ℤ) ∣ 2*a := by
    have he : ((2*a : ℤ) : ZMod 4) = 0 := by push_cast; exact hs _ _ hm
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  omega

theorem gaussianIntegral (x y : ℚ) (h : IsIntegral ℤ ((x : Qbar) + y * algebraicI)) :
    ∃ a b : ℤ, x = a ∧ y = b := by
  have hc : IsIntegral ℤ (algebraicConj ((x : Qbar) + y * algebraicI)) :=
    h.map algebraicConj.toRingHom.toIntAlgHom
  rw [map_add,map_mul,map_ratCast,map_ratCast,algebraicConj_I] at hc
  have hi : IsIntegral ℤ algebraicI := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [algebraicI_sq]
    exact isIntegral_one.neg
  obtain ⟨a,ha⟩ := integer_of_integral_cast (2*x) (by
    convert h.add hc using 1
    push_cast
    ring)
  obtain ⟨b,hb⟩ := integer_of_integral_cast (2*y) (by
    convert (h.sub hc).mul hi.neg using 1
    push_cast
    linear_combination 2 * (y : Qbar) * algebraicI_sq)
  obtain ⟨n,hn⟩ := integer_of_integral_cast (x^2+y^2) (by
    convert h.mul hc using 1
    push_cast
    linear_combination (y : Qbar)^2 * algebraicI_sq)
  have hs : a^2 + b^2 = 4*n := by
    have he : (a : ℚ)^2 + (b : ℚ)^2 = 4*n := by rw [ha,hb,hn]; ring
    exact_mod_cast he
  obtain ⟨u,hu⟩ := half_coeff a b n hs
  obtain ⟨v,hv⟩ := half_coeff b a n (by rw [add_comm,hs])
  rw [hu] at ha
  rw [hv] at hb
  push_cast at ha hb
  exact ⟨u,v,by linarith,by linarith⟩

#print axioms gaussianIntegral
end
end Q484.Curve
