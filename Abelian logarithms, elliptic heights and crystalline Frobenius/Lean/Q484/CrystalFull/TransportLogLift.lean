import Q484.CrystalFull.TransportLogNil

namespace Q484.Crystal
universe u
variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
  (δ : Derivation R T T) (res : T →ₗ[R] R)

theorem transport_dlog_power (y z : T) (hz : y*z = 1) (q : ℕ) :
    res (z^q * δ (y^q)) = (q:R) * res (z * δ y) := by
  induction q with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ q ih =>
    have e : z^(q+1) * δ (y^(q+1)) = z * δ y + z^q * δ (y^q) := by
      have p : y^q*z^q = 1 := by rw [← mul_pow,hz,one_pow]
      rw [pow_succ,pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      linear_combination z * δ y * p + z^q * δ (y^q) * hz
    rw [e,map_add,ih,Nat.cast_succ]
    ring

theorem transport_dlog_lift (ex : ∀ x, res (δ x) = 0)
    {I : Ideal T} (h : DividedPowers I) (y z u v : T) (q : ℕ)
    (hy : y*z = 1) (hu : u*v = 1) (hx : u*z^q-1 ∈ I)
    (hp : compatiblePD R h (u*z^q-1)) (nil : IsNilpotent (u*z^q-1)) :
    res (v * δ u) = (q:R) * res (z * δ y) := by
  have p : y^q*z^q = 1 := by rw [← mul_pow,hy,one_pow]
  have inv : (1+(u*z^q-1))*(v*y^q) = 1 := by
    rw [show 1+(u*z^q-1) = u*z^q by ring,mul_mul_mul_comm,hu,mul_comm (z^q),p,one_mul]
  have a := transport_log_nil δ res ex h _ _ hx hp inv nil
  have b := congrArg δ p
  rw [Derivation.leibniz,Derivation.map_one_eq_zero,smul_eq_mul,smul_eq_mul] at b
  have eq : v*y^q * δ (u*z^q-1) = v * δ u - z^q * δ (y^q) := by
    rw [map_sub,Derivation.map_one_eq_zero,sub_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    linear_combination y^q * δ (z^q) * hu + v * δ u * p + b
  rw [eq,map_sub,transport_dlog_power δ res y z hy] at a
  exact sub_eq_zero.mp a

end Q484.Crystal

