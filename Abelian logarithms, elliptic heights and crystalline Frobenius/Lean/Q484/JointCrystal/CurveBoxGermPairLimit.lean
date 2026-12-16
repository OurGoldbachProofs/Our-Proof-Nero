import Q484.Geometry.Limit

namespace Q484.JointCrystal
open Filter Topology
variable {K G : Type*} [NontriviallyNormedField K] [CharZero K] [AddCommGroup G]

private theorem germAxisLimit (p : ℕ) (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (g : K → K) (a : K) (g0 : g 0 = 0)
    (hg : Tendsto (fun t => g t/t) (𝓝[≠] 0) (𝓝 a)) (x : K) :
    Tendsto (fun k : ℕ => ((p : K)^k)⁻¹ * g ((p : K)^k*x)) atTop (𝓝 (a*x)) := by
  by_cases hx : x = 0
  · simp [hx,g0]
  have hn (k : ℕ) : (p : K)^k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne')
  have ht : Tendsto (fun k : ℕ => (p : K)^k*x) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).mul_const x,
      Eventually.of_forall fun k => mul_ne_zero (hn k) hx⟩
  apply ((hg.comp ht).mul_const x).congr'
  filter_upwards with k
  simp only [Function.comp_apply]
  have h := hn k
  field_simp

theorem curveBoxGermPairLimit (p : ℕ) (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (L : AddSubgroup (K × K)) (l : L →+ G) (f : G → K × K)
    (g h : K → K) (a : K) (g0 : g 0 = 0) (h0 : h 0 = 0)
    (hg : Tendsto (fun t => g t/t) (𝓝[≠] 0) (𝓝 1))
    (hh : Tendsto (fun t => h t/t) (𝓝[≠] 0) (𝓝 a))
    (law : ∀ᶠ t in 𝓝 (0 : K), ∀ z : L, z.val.1 = t → f (l z) = (g t,z.val.2+h t))
    (z : L) : Geometry.ParameterLimit (K := K) p f (l z) (z.val.1,z.val.2+a*z.val.1) := by
  refine ⟨1,by decide,?_⟩
  intro m _
  simp only [mul_one]
  have scale (n : ℕ) (u : L) : (n • u : L).val = ((n : K)*u.val.1,(n : K)*u.val.2) := by
    change L.subtype (n • u) = _
    rw [map_nsmul]
    change n • (u.val.1,u.val.2) = _
    rw [Prod.smul_mk,nsmul_eq_mul,nsmul_eq_mul]
  have step (u : L) : Tendsto (fun k : ℕ => ((p : K)^k)⁻¹ • f (l ((p^k) • u)))
      atTop (𝓝 (u.val.1,u.val.2+a*u.val.1)) := by
    have first := germAxisLimit p hp hc g 1 g0 hg u.val.1
    rw [one_mul] at first
    have second := (germAxisLimit p hp hc h a h0 hh u.val.1).const_add u.val.2
    have ht : Tendsto (fun k : ℕ => (p : K)^k*u.val.1) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).mul_const u.val.1
    apply (first.prodMk_nhds second).congr'
    filter_upwards [ht.eventually law] with k hk
    have e := hk ((p^k) • u) (by rw [scale,Nat.cast_pow])
    rw [e,scale,Nat.cast_pow,Prod.smul_mk,smul_eq_mul,smul_eq_mul,mul_add,
      inv_mul_cancel_left₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne'))]
  have hs := step (m • z)
  have eq : ((m • z : L).val.1,(m • z : L).val.2+a*(m • z : L).val.1) =
      m • (z.val.1,z.val.2+a*z.val.1) := by
    rw [scale,Prod.smul_mk,nsmul_eq_mul,nsmul_eq_mul]
    simp only [mul_add,mul_left_comm a (m : K)]
  rw [eq] at hs
  simpa only [map_nsmul] using hs

end Q484.JointCrystal

