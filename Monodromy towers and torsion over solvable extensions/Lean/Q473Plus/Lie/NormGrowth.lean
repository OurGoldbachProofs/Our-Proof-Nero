import Q473Plus.Lie.Growth
namespace Q473Plus.Lie

theorem norm_growth {R K V : Type*} [CommRing R] [NormedField K]
    [NormedAddCommGroup V] [Module R V] [NormedSpace K V]
    (b : V →ₗ[R] V →ₗ[R] V) (B : V →ₗ[K] V →ₗ[K] V)
    (agree : ∀ x y, b x y = B x y)
    (L : Submodule R V) (ball : ∀ x, ‖x‖ ≤ 1 → x ∈ L)
    (p d : R) (hd : d * 2 = p) (π : K) (hp : 0 < ‖π‖) (hlt : ‖π‖ < 1)
    (compat : ∀ x : V, p • x = π • x)
    (φ : V →ₗ[K] K) (e f H : V)
    (ef : B e f = H) (he : B H e = (2 : K) • e) (hf : B f H = (2 : K) • f)
    {h s k : ℕ} (se : ‖e‖ ≤ (‖π‖^s)⁻¹) (sf : ‖f‖ ≤ (‖π‖^s)⁻¹)
    (sh : ‖H‖ ≤ (‖π‖^s)⁻¹)
    (det : ‖π‖^s ≤ ‖φ e‖ ∨ ‖π‖^s ≤ ‖φ f‖ ∨ ‖π‖^s ≤ ‖φ H‖)
    (deep : ∀ x ∈ layer b L h, ‖φ x‖ ≤ ‖π‖^k) :
    k ≤ loss s h + 2*s := by
  have pow (n : ℕ) (x : V) : p^n • x = π^n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ' π,mul_smul,ih,compat,mul_smul]
  have mem (x : V) (hx : ‖x‖ ≤ (‖π‖^s)⁻¹) : π^s • x ∈ L := by
    apply ball
    rw [norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans (mul_inv_cancel₀ (by positivity)).le
  have two (x : V) : (2 : R) • x = (2 : K) • x := by rw [two_smul R,two_smul K]
  have hm := triple_mem (b := b) (s := s) hd (mem _ se) (mem _ sf) (mem _ sh)
    (by rw [agree,map_smul B,LinearMap.smul_apply,map_smul,ef,pow])
    (by rw [agree,map_smul B,LinearMap.smul_apply,map_smul,he,mul_smul,two,pow]
        simp only [← mul_smul]; ring_nf)
    (by rw [agree,map_smul B,LinearMap.smul_apply,map_smul,hf,mul_smul,two,pow]
        simp only [← mul_smul]; ring_nf) h
  have aux (x : V) (hx : ‖π‖^s ≤ ‖φ x‖)
      (hmx : p^loss s h • π^s • x ∈ layer b L h) : k ≤ loss s h + 2*s := by
    have hdeep := deep _ hmx
    rw [pow, map_smul, map_smul, norm_smul, norm_smul,norm_pow,norm_pow] at hdeep
    have le : ‖π‖^(loss s h + 2*s) ≤ ‖π‖^k := by
      rw [two_mul, pow_add, pow_add]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by positivity))
        (by positivity)).trans hdeep
    by_contra! hlt'
    have he := pow_le_pow_of_le_one hp.le hlt.le
      (show loss s h + 2*s + 1 ≤ k from hlt')
    rw [pow_succ] at he
    exact (not_lt.mpr le) (he.trans_lt (mul_lt_of_lt_one_right (by positivity) hlt))
  rcases det with a | a | a
  · exact aux e a hm.1
  · exact aux f a hm.2.1
  · exact aux H a hm.2.2

end Q473Plus.Lie
