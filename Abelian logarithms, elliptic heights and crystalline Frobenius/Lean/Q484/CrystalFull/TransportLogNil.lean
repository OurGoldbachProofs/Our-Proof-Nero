import Q484.Crystal.KahlerBasePD

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
  (δ : Derivation R T T) (res : T →ₗ[R] R)
  (ex : ∀ x, res (δ x) = 0)

include ex in
theorem transport_log_nil {I : Ideal T} (h : DividedPowers I)
    (x z : T) (hx : x ∈ I) (hp : compatiblePD R h x)
    (hz : (1+x)*z = 1) (nil : IsNilpotent x) : res (z * δ x) = 0 := by
  have a (n : ℕ) : res (x^n * δ x) = 0 := by
    have eq := congrArg δ.liftKaehlerDifferential (hp n)
    rw [δ.liftKaehlerDifferential_comp_D,map_smul,δ.liftKaehlerDifferential_comp_D,
      smul_eq_mul] at eq
    rw [← h.factorial_mul_dpow_eq_pow hx,mul_assoc,← eq,← smul_eq_mul,
      Nat.cast_smul_eq_nsmul,map_nsmul,ex,smul_zero]
  obtain ⟨n,hn⟩ := nil
  have b : res (x^n * z * δ x) = 0 := by rw [hn,zero_mul,zero_mul,map_zero]
  clear hn
  induction n with
  | zero => simpa using b
  | succ n ih =>
    apply ih
    have eq : x^n * z * δ x = x^n * δ x - x^(n+1) * z * δ x := by
      linear_combination x^n * δ x * hz
    rw [eq,map_sub,a,b,sub_zero]

end Q484.Crystal
