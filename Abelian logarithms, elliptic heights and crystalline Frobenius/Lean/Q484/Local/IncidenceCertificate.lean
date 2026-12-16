import Q484.Local.Proximity

namespace Q484.Local
open MvPolynomial

variable {k σ I J : Type*} [Field k] [Finite σ] [Fintype I] [Fintype J]

/-- The affine graph ideal plus the ideal of the hyperplane equations.
Keep witnesses in the original coefficient ring. -/
private def incidenceIdeal {R : Type*} [CommRing R] (G : Ideal R) (y : I → R) :
    Ideal R where
  carrier := {p | ∃ a : I → R, p - ∑ i, a i * y i ∈ G}
  zero_mem' := ⟨fun _ => 0, by simp⟩
  add_mem' := by
    rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨fun i => a i + b i, ?_⟩
    simp only [add_mul, Finset.sum_add_distrib]
    rw [add_sub_add_comm]
    exact G.add_mem ha hb
  smul_mem' := by
    rintro r p ⟨a, ha⟩
    refine ⟨fun i => r * a i, ?_⟩
    simp only [smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← mul_sub]
    exact G.mul_mem_left r ha

/-- §3.2, lines 919–922. Geometric vanishing on the affine graph with all
hyperplane coordinates zero gives a common positive exponent over k.
The finite index J can include all dehomogenized incidence equations. -/
theorem incidence_certificate (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L]
    (G : Ideal (MvPolynomial σ k)) (y : I → MvPolynomial σ k)
    (H : J → MvPolynomial σ k)
    (vanish : ∀ z : σ → L, (∀ p ∈ G, aeval z p = 0) →
      (∀ i, aeval z (y i) = 0) → ∀ j, aeval z (H j) = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : J → I → MvPolynomial σ k,
      ∀ j, H j ^ m - ∑ i, a j i * y i ∈ G := by
  classical
  let D := incidenceIdeal G y
  have rad (j : J) : H j ∈ D.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L) D]
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    have h := mem_zeroLocus_iff.mp hz
    refine vanish z (fun p hp => h p ?_) (fun i => h (y i) ?_) j
    · exact ⟨fun _ => 0, by simpa using hp⟩
    · refine ⟨fun l => if l = i then 1 else 0, ?_⟩
      simp [ite_mul]
  choose n hn using (show ∀ j, ∃ n : ℕ, H j ^ n ∈ D from rad)
  let m := (∑ j, n j) + 1
  have hm (j : J) : H j ^ m ∈ D := by
    have hle : n j ≤ m := (Finset.single_le_sum (f := n)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Nat.le_succ _)
    obtain ⟨r, hr⟩ := pow_dvd_pow (H j) hle
    rw [hr, mul_comm]
    exact D.mul_mem_left r (hn j)
  choose a ha using (show ∀ j, ∃ a : I → MvPolynomial σ k,
    H j ^ m - ∑ i, a i * y i ∈ G from hm)
  exact ⟨m, Nat.succ_pos _, a, ha⟩

variable {F : Type*} [NormedField F]

theorem incidence_evaluation (G : Ideal (MvPolynomial σ k))
    (y a : I → MvPolynomial σ k) (H : MvPolynomial σ k) (m : ℕ)
    (cert : H ^ m - ∑ i, a i * y i ∈ G) (ψ : MvPolynomial σ k →+* F)
    (hg : ∀ p ∈ G, ψ p = 0) :
    ψ H ^ m = ∑ i, ψ (a i) * ψ (y i) := by
  have h := hg _ cert
  rw [map_sub, map_pow, map_sum, sub_eq_zero] at h
  simpa only [map_mul] using h

theorem incidence_distance (G : Ideal (MvPolynomial σ k))
    (y a : I → MvPolynomial σ k) (H : MvPolynomial σ k) (m : ℕ)
    (cert : H ^ m - ∑ i, a i * y i ∈ G) (ψ : MvPolynomial σ k →+* F)
    (hg : ∀ p ∈ G, ψ p = 0) (hn : ψ H ≠ 0)
    (R : Subring F) (hR : ∀ t : R, ‖(t : F)‖ ≤ 1)
    (ultra : ∀ s t : F, ‖s + t‖ ≤ max ‖s‖ ‖t‖)
    (x : I → R) (hx : ∀ i, ψ (y i) = (x i : F))
    (B : ℝ) (ha : ∀ i, ‖ψ (a i) / ψ H ^ m‖ ≤ Real.exp B) :
    ∃ i, Real.exp (-B) ≤ hyperplaneDistance R hR ultra (x i) := by
  have he : (1 : F) = ∑ i, ψ (a i) / ψ H ^ m * ψ (y i) := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [← incidence_evaluation G y a H m cert ψ hg, div_self (pow_ne_zero m hn)]
  obtain ⟨i, _, hi⟩ := certificate_distance R hR ultra Finset.univ Finset.univ id
    (fun i _ => Finset.mem_univ i) x (fun i => ψ (a i) / ψ H ^ m)
    (fun i => ψ (y i)) 1 norm_one he B 0 (fun i _ => ha i)
    (fun i _ => by simp [hx])
  exact ⟨i, by simpa using hi⟩

end Q484.Local
