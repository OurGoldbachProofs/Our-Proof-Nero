import Q484.Crystal.TraceTransportRelatedMap
import Q484.Crystal.TraceTransportPowerSystem

namespace Q484.Crystal
open MvPowerSeries
universe u
variable {R σ : Type u} [CommRing R] [IsLocalRing R]

theorem transport_one_level_dvd (d x : R) (hx : ¬ IsUnit x) (r : ℕ)
    (hd : Ideal.Quotient.mk ((Ideal.span {x})^(r+1)) d =
      Ideal.Quotient.mk ((Ideal.span {x})^(r+1)) (x^r)) : d ∣ x^r := by
  have hm := Ideal.Quotient.eq.mp hd
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hm
  obtain ⟨y,hy⟩ := hm
  have hu : IsUnit (1 + x*y) := by
    have h : (1 + x*y) + x*(-y) = 1 := by ring
    exact (IsLocalRing.isUnit_or_isUnit_of_add_one h).resolve_right
      (fun e => hx (isUnit_of_mul_isUnit_left e))
  have eq : d = x^r * (1 + x*y) := by
    rw [pow_succ] at hy
    linear_combination hy
  obtain ⟨v,hv⟩ := hu
  refine ⟨↑v⁻¹,?_⟩
  rw [eq,← hv,mul_assoc,Units.mul_inv,mul_one]

variable {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
set_option maxHeartbeats 7000000

theorem transport_reference_level
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) [A.IsElliptic]
    (hq : 1 < p^r) (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)})
    (hu : ¬ IsUnit (p:MvPowerSeries σ R)) (hx : ¬ IsUnit (p:R)) :
    let B := A.map constantCoeff
    let J := (Ideal.span {(p:R)})^(r+1)
    let h := trace_transport_power_related A r hq hc
    ∀ P : TraceFrobAction (traceTransportPadicPD p (R ⧸ J)) (p^(r+1))
      (B.map (Ideal.Quotient.mk J)) (B.map (Ideal.Quotient.mk J)) (p^r),
      P.matrix.det = (p : R ⧸ J)^r →
      ((h.matrix hu).map constantCoeff).det ∣ ((p^r:ℕ):R) := by
  intro B J h P hd
  have eq : (A.map (expand (p^r) (by omega)).toRingHom).map constantCoeff = B := by

    have e : (constantCoeff : MvPowerSeries σ R →+* R).comp
        (expand (p^r) (by omega)).toRingHom = constantCoeff :=
      RingHom.ext (fun x => constantCoeff_expand (p^r) (by omega) x)
    exact congrArg (fun f : MvPowerSeries σ R →+* R => A.map f) e
  obtain ⟨k,hk⟩ := h.specialize hu constantCoeff hx B eq
  rw [hk,Nat.cast_pow]
  apply transport_one_level_dvd _ _ hx
  have red := trace_complete_frob_reduce B B hx r k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 r _ P
  change (k.matrix hx).map (Ideal.Quotient.mk J) = P.matrix at red
  change Ideal.Quotient.mk J (k.matrix hx).det = Ideal.Quotient.mk J ((p:R)^r)
  rw [RingHom.map_det]
  change ((k.matrix hx).map (Ideal.Quotient.mk J)).det = Ideal.Quotient.mk J ((p:R)^r)
  rw [red,hd,map_pow,map_natCast]

/-- One cup product on a pair of generating classes suffices. The formula
uses the row convention for the pullback on the column of basis classes. -/
theorem transport_pair_degree {S H : Type*} [CommRing S] [AddCommGroup H] [Module S H]
    (P : Matrix (Fin 2) (Fin 2) S) (q : S) (e f : H) (T : H →ₗ[S] H)
    (pair : H →ₗ[S] H →ₗ[S] S)
    (alt : ∀ x, pair x x = 0) (unit : IsUnit (pair e f))
    (he : T e = P 0 0 • e + P 0 1 • f)
    (hf : T f = P 1 0 • e + P 1 1 • f)
    (pull : pair (T e) (T f) = q * pair e f) : P.det = q := by
  have skew : pair f e = -pair e f := by
    have z := alt (e+f)
    simp only [map_add,LinearMap.add_apply,alt,zero_add,add_zero] at z
    exact eq_neg_of_add_eq_zero_left (by linear_combination z)
  have h : P.det * pair e f = q * pair e f := by
    rw [← pull,he,hf,Matrix.det_fin_two]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,alt,skew]
    ring
  exact unit.mul_left_inj.mp h
theorem TraceFrobAction.transport_degree {S : Type u} [CommRing S]
    {W : WeierstrassCurve.Affine S} [W.IsElliptic] {I : Ideal S}
    {g : DividedPowers I} {N q : ℕ} (P : TraceFrobAction g N W W q)
    (pair : (S × S) →ₗ[S] (S × S) →ₗ[S] S)
    (alt : ∀ x, pair x x = 0) (unit : IsUnit (pair (1,0) (0,1)))
    (pull : pair (P.coords (1,0)) (P.coords (0,1)) = (q:S) * pair (1,0) (0,1)) :
    P.matrix.det = (q:S) := by
  refine transport_pair_degree P.matrix q (1,0) (0,1) P.coords pair alt unit ?_ ?_ pull
  · change P.coords (1,0) = (P.coords (1,0)).1 • ((1,0) : S × S) +
      (P.coords (1,0)).2 • ((0,1) : S × S)
    ext <;> simp
  · change P.coords (0,1) = (P.coords (0,1)).1 • ((1,0) : S × S) +
      (P.coords (0,1)).2 • ((0,1) : S × S)
    ext <;> simp
end Q484.Crystal



