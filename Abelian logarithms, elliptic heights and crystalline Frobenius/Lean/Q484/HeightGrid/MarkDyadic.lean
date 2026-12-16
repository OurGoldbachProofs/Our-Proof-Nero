import Q484.HeightGrid.MarkConstant
import Q484.Division.Receive

namespace Q484.HeightGrid
open NumberField IsDedekindDomain MvPolynomial Q484.Division
noncomputable section

theorem dyadic_dvd {bits power base N u v a b : ℕ}
    (ha : 2^a ∣ base) (hb : 2^b ∣ N) (hc : bits*power ≤ a*u+b*v) :
    2^(bits*power) ∣ base^u*N^v := by
  refine dvd_trans (pow_dvd_pow 2 hc) ?_
  rw [pow_add, pow_mul, pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd ha u) (pow_dvd_pow_of_dvd hb v)

variable {F : Type} [Field F] [NumberField F]

theorem dyadic_mem {bits power base N u v : ℕ}
    (hd : 2^(bits*power) ∣ base^u*N^v) :
    ((base^u*N^v : ℕ) : 𝓞 F) ∈ (Ideal.span {(↑((2:ℕ)^bits):𝓞 F)})^power := by
  rw [Ideal.span_singleton_pow, ← Nat.cast_pow, ← pow_mul, Ideal.mem_span_singleton]
  obtain ⟨r,hr⟩ := hd
  rw [hr, Nat.cast_mul]
  exact dvd_mul_right _ _

variable {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [hp : Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [hw : place.LiesOver (Ideal.span {(p : ℤ)})]
    (w : ↥(primesOverFinset place (𝓞 F)))

theorem receive_two :
    ‖algebraMap F (receiveField F p place w) (2:F)‖ =
      (if p = 2 then (2:ℝ) else 1)⁻¹ := by
  by_cases h : p = 2
  · subst p
    simpa using receive_norm F 2 place w
  rw [if_neg h, inv_one]
  have hwo : w.val.LiesOver (Ideal.span {(p:ℤ)}) :=
    placeAbove_liesOver_int (NeZero.ne place) w hw
  have h2 : (2 : 𝓞 F) ∉ w.val := by
    intro he
    have hd := (Ideal.mem_of_liesOver w.val (Ideal.span {(p:ℤ)}) (2:ℤ)).mpr
      (by simpa using he)
    rw [Ideal.mem_span_singleton] at hd
    have hd' : p ∣ 2 := by exact_mod_cast hd
    exact h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd')
  simpa only [map_ofNat] using receive_unit F p place w 2 h2

theorem receive_dyadic {bits power : ℕ} {x : F}
    (hint : Q484.Smooth.IdealClears ((Ideal.span {(↑((2:ℕ)^bits):𝓞 F)})^power) x) :
    ‖algebraMap F (receiveField F p place w) x‖ ≤
      (if p = 2 then (2:ℝ) else 1)^(bits*power) := by
  have hmem : (2 : 𝓞 F)^(bits*power) ∈ (Ideal.span {(↑((2:ℕ)^bits):𝓞 F)})^power := by
    rw [Ideal.span_singleton_pow, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨z,hz⟩ := hint _ hmem
  have hm := (receive_localRing F p place w _).mpr (Q484.Upper.nodeRing_mem F w.val z)
  rw [map_pow, map_ofNat] at hz
  rw [← hz, map_mul, norm_mul, map_pow, norm_pow, receive_two p place w, inv_pow] at hm
  have hpos : 0 < (if p = 2 then (2:ℝ) else 1) := by split <;> norm_num
  simpa only [mul_one] using (inv_mul_le_iff₀ (pow_pos hpos _)).mp hm

theorem MatrixExpansion.dyadic {I J X Y : Type} [Nonempty (MarkParam I J)]
    (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* receiveField F p place w)
    (R : MarkParam I J → ℝ) (hφ : ∀ x, φ (C x) = algebraMap F (receiveField F p place w) x)
    (M : Matrix X Y F) {base N factor cut deg jet u v bits power : ℕ}
    (hu : u ≤ deg+jet) (hv : v ≤ deg+jet) (hd : 2^(bits*power) ∣ base^u*N^v)
    (hint : ∀ i j, Q484.Smooth.IdealClears ((Ideal.span {(↑((2:ℕ)^bits):𝓞 F)})^power) (M i j)) :
    MatrixExpansion c φ R base N factor cut deg jet
      ((if p = 2 then (2:ℝ) else 1)^(bits*power))
      (M.map (algebraMap F (receiveField F p place w))) := by
  refine MatrixExpansion.constant_of_ideal c φ R _ hφ M hu hv ?_ (dyadic_mem hd) hint
    (fun i j => receive_dyadic p place w (hint i j))
  exact pow_nonneg (by split <;> norm_num) _

end
end Q484.HeightGrid
