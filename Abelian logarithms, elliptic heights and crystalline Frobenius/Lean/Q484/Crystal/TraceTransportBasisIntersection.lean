import Q484.Crystal.TraceTransportBasisLaurent

namespace Q484.Crystal
open Polynomial
variable (R : Type*) [CommRing R] {B : Type*} [CommRing B] [Algebra R B]
  (y : B) (T : Type*) [CommRing T] [Algebra R T] [Algebra B T]
  [IsScalarTower R B T] [IsLocalization.Away y T]
  (e : B ≃ₗ[R] (Fin 3 → R[X])) (hy : ∀ f : Fin 3 → R[X], e.symm (fun i => X * f i) = y * e.symm f)
local notation "ι" => algebraMap B T

private theorem trace_intersection_den (t : T) : ∃ (n : ℕ) (a : B), t * ι y ^ n = ι a := by
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj (Submonoid.powers y) t
  obtain ⟨n,hn⟩ := s.property
  change y^n = (s : B) at hn
  exact ⟨n,a,by rw [← map_pow,hn]; exact hs⟩

include hy in
private theorem trace_intersection_shift (a : B) (n : ℕ) (i : Fin 3) (j : ℤ) :
    traceLaurentLeft (e (y^n * a)) i (j+n) = traceLaurentLeft (e a) i j := by
  have ey (b : B) : e (y*b) = fun k => X * e b k := by
    apply e.symm.injective
    rw [e.symm_apply_apply,hy,e.symm_apply_apply]
  have step (b : B) (k : ℤ) :
      traceLaurentLeft (e (y*b)) i (k+1) = traceLaurentLeft (e b) i k := by
    rw [ey,trace_laurent_left,trace_laurent_left]
    by_cases h : 0 ≤ k
    · rw [ite_eq_left (by omega),ite_eq_left h,show (k+1).toNat = k.toNat+1 by omega,coeff_X_mul]
    · rw [ite_eq_right h]
      by_cases hk : k = -1
      · subst k; simp
      · rw [ite_eq_right (by omega)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,Nat.cast_succ,← add_assoc,step,ih]

include hy in
private theorem trace_intersection_read (t : T) :
    ∃ F : Fin 3 → ℤ →₀ R, ∀ (n : ℕ) (a : B), t * ι y ^ n = ι a →
      ∀ i j, F i j = traceLaurentLeft (e a) i (j+n) := by
  obtain ⟨m,b,hb⟩ := trace_intersection_den y T t
  let f : ℤ → ℤ := fun j => j+m
  have hf : Function.Injective f := fun _ _ h => add_right_cancel h
  refine ⟨fun i => Finsupp.comapDomain f (traceLaurentLeft (e b) i) hf.injOn,?_⟩
  intro n a ha i j
  change traceLaurentLeft (e b) i (j+m) = _
  have hc : ι (y^n*b) = ι (y^m*a) := by
    rw [map_mul,map_mul,map_pow,map_pow,← hb,← ha]; ring
  obtain ⟨s,hs⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers y) T).mp hc
  obtain ⟨k,hk⟩ := s.property
  change y^k = (s : B) at hk
  have h : y^(k+n)*b = y^(k+m)*a := by
    rw [pow_add,pow_add,mul_assoc,mul_assoc,hk]; exact hs
  rw [← trace_intersection_shift R y e hy b (k+n) i (j+m),
    ← trace_intersection_shift R y e hy a (k+m) i (j+n),h]
  rw [show j+m+((k+n : ℕ) : ℤ) = j+n+((k+m : ℕ) : ℤ) by omega]

include hy in
set_option maxHeartbeats 1600000 in
theorem trace_transport_basis_intersection_fraction :
    ∃ E : T ≃ₗ[R] (Fin 3 → ℤ →₀ R), ∀ (t : T) (n : ℕ) (a : B), t * ι y ^ n = ι a →
      ∀ i j, E t i j = traceLaurentLeft (e a) i (j+n) := by
  choose F read using trace_intersection_read R y T e hy
  have unit (n : ℕ) : IsUnit (ι y ^ n) := by
    rw [← map_pow]
    exact IsLocalization.map_units T (⟨y^n,n,rfl⟩ : Submonoid.powers y)
  let L : T →ₗ[R] (Fin 3 → ℤ →₀ R) := {
    toFun := F
    map_add' := by
      intro t s
      obtain ⟨n,a,ha⟩ := trace_intersection_den y T t
      obtain ⟨m,b,hb⟩ := trace_intersection_den y T s
      have ht : t * ι y ^ (n+m) = ι (a*y^m) := by rw [pow_add,← mul_assoc,ha,map_mul,map_pow]
      have hs : s * ι y ^ (n+m) = ι (b*y^n) := by
        rw [add_comm n m,pow_add,← mul_assoc,hb,map_mul,map_pow]
      have h : (t+s) * ι y ^ (n+m) = ι (a*y^m+b*y^n) := by rw [add_mul,ht,hs,map_add]
      funext i
      apply Finsupp.ext
      intro j
      rw [Pi.add_apply,Finsupp.add_apply,read _ _ _ h,read _ _ _ ht,read _ _ _ hs]
      simp only [trace_laurent_left,map_add,Pi.add_apply,coeff_add]
      split <;> simp
    map_smul' := by
      intro c t
      obtain ⟨n,a,ha⟩ := trace_intersection_den y T t
      have hc : (c • t) * ι y ^ n = ι (c • a) := by
        rw [smul_mul_assoc,ha,Algebra.smul_def,Algebra.smul_def,map_mul,
          ← IsScalarTower.algebraMap_apply R B T]
      funext i
      apply Finsupp.ext
      intro j
      rw [RingHom.id_apply,Pi.smul_apply,Finsupp.smul_apply,read _ _ _ hc,read _ _ _ ha]
      simp only [trace_laurent_left,map_smul,Pi.smul_apply]
      split <;> simp }
  refine ⟨LinearEquiv.ofBijective L ⟨?_,?_⟩,read⟩
  · intro t s h
    have zero : F (t-s) = 0 := show L (t-s) = 0 by rw [map_sub,h,sub_self]
    obtain ⟨n,a,ha⟩ := trace_intersection_den y T (t-s)
    have az : a = 0 := by
      apply e.injective
      rw [map_zero]
      funext i
      apply Polynomial.ext
      intro k
      have h₀ := read (t-s) n a ha i ((k : ℤ)-n)
      rw [zero,sub_add_cancel,trace_laurent_left] at h₀
      simpa using h₀.symm
    apply sub_eq_zero.mp
    apply (unit n).mul_right_cancel
    rw [ha,az,map_zero,zero_mul]
  · intro G
    obtain ⟨n,p,hp⟩ := trace_laurent_clear G
    obtain ⟨u,hu⟩ := unit n
    let t := ι (e.symm p) * (↑u⁻¹ : T)
    have ht : t * ι y ^ n = ι (e.symm p) := by
      unfold t
      rw [← hu,mul_assoc,Units.inv_mul,mul_one]
    refine ⟨t,?_⟩
    change F t = G
    funext i
    apply Finsupp.ext
    intro j
    rw [read _ _ _ ht,e.apply_symm_apply,hp i j]

include hy in
theorem trace_transport_basis_intersection :
    ∃ E : T ≃ₗ[R] (Fin 3 → ℤ →₀ R),
      (∀ f, E (ι (e.symm f)) = traceLaurentLeft f) ∧
      ∀ (t : T) (n : ℕ) (i : Fin 3) (j : ℤ), E (t * ι y ^ n) i (j+n) = E t i j := by
  obtain ⟨E,read⟩ := trace_transport_basis_intersection_fraction R y T e hy
  refine ⟨E,?_,?_⟩
  · intro f
    funext i
    apply Finsupp.ext
    intro j
    simpa using read (ι (e.symm f)) 0 (e.symm f) (by simp) i j
  · intro t n i j
    obtain ⟨m,a,ha⟩ := trace_intersection_den y T t
    have ht : t * ι y ^ n * ι y ^ m = ι (y^n * a) := by
      rw [map_mul,map_pow,← ha]; ring
    rw [read _ _ _ ht,read _ _ _ ha,show j+n+(m:ℤ) = j+m+(n:ℤ) by omega,
      trace_intersection_shift R y e hy]

end Q484.Crystal


