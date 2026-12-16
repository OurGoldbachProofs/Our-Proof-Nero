import Mathlib

namespace Q484.Crystal

private theorem avoid_square (q : ℕ) (hq : q.Prime) (a : ℤ) (ha : ¬ (q : ℤ) ∣ a)
    (b : ℚ) (hb : b ≠ 0) (hn : ¬ q ∣ b.num.natAbs) (hd : ¬ q ∣ b.den) :
    ¬ IsSquare (((q : ℚ) * (a : ℚ)) / b) := by
  rintro ⟨r, hr⟩
  have eq : (q : ℤ) * a * b.den * (r.den : ℤ)^2 = b.num * r.num^2 := by
    have h : (q : ℚ) * a * b.den * (r.den : ℚ)^2 = b.num * (r.num : ℚ)^2 := by
      rw [(div_eq_iff hb).mp hr, ← Rat.den_mul_eq_num b, ← Rat.den_mul_eq_num r]
      ring
    exact_mod_cast h
  have pr : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have nd : ¬ (q : ℤ) ∣ (b.den : ℤ) := by exact_mod_cast hd
  have nn : ¬ (q : ℤ) ∣ b.num := by
    intro h
    exact hn (by simpa using Int.natAbs_dvd_natAbs.mpr h)
  have hdiv : (q : ℤ) ∣ b.num * r.num^2 := by
    rw [← eq, mul_assoc, mul_assoc]
    exact dvd_mul_right _ _
  have hu := pr.dvd_of_dvd_pow ((pr.dvd_or_dvd hdiv).resolve_left nn)
  obtain ⟨u,hu'⟩ := hu
  rw [hu'] at eq
  have e : a * b.den * (r.den : ℤ)^2 = q * (b.num * u^2) := by
    apply mul_left_cancel₀ pr.ne_zero
    linear_combination eq
  have hv : (q : ℤ) ∣ a * b.den * (r.den : ℤ)^2 := ⟨_,e⟩
  have hden := pr.dvd_of_dvd_pow ((pr.dvd_or_dvd hv).resolve_left
    (fun h => (pr.dvd_or_dvd h).elim ha nd))
  have hnum : q ∣ r.num.natAbs := by
    rw [hu', Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_right _ _
  have hd' : q ∣ r.den := by exact_mod_cast hden
  exact hq.not_dvd_one (by simpa [r.reduced.gcd_eq_one] using Nat.dvd_gcd hnum hd')

theorem exists_new_split_class (p : ℕ) (hp : p.Prime) (s : Finset ℚ)
    (hs : ∀ b ∈ s, b ≠ 0) :
    ∃ d : ℤ, d < 0 ∧ d ≡ 1 [ZMOD (8 * (p : ℤ))] ∧ ∀ b ∈ s, ¬ IsSquare ((d : ℚ) / b) := by
  let N := s.sup (fun b => b.num.natAbs + b.den)
  have pp := hp.pos
  obtain ⟨q,hq,hgt,hmod⟩ := Nat.exists_prime_gt_modEq_one (8*p+N) (by positivity : 8*p ≠ 0)
  have qp := hq.pos
  refine ⟨(q : ℤ) * (1-8*p), mul_neg_of_pos_of_neg (by positivity) (by omega), ?_, ?_⟩
  · have hq' : (q : ℤ) ≡ 1 [ZMOD (8*(p : ℤ))] := by exact_mod_cast hmod
    have hm : (1-8*(p : ℤ)) ≡ 1 [ZMOD (8*(p : ℤ))] := by
      rw [Int.modEq_iff_dvd]
      ring_nf
      exact dvd_refl _
    simpa using hq'.mul hm
  · intro b hb
    rw [Int.cast_mul, Int.cast_natCast]
    have hle : b.num.natAbs + b.den ≤ N := Finset.le_sup (f := fun x : ℚ => x.num.natAbs + x.den) hb
    apply avoid_square q hq _ _ b (hs b hb)
    · have bn : b.num.natAbs ≠ 0 := by simpa using hs b hb
      exact fun h => by have := Nat.le_of_dvd (by omega : 0 < b.num.natAbs) h; omega
    · exact fun h => by have := Nat.le_of_dvd b.den_pos h; omega
    · intro h
      have hl := Int.le_of_dvd (by omega : 0 < -(1-8*(p : ℤ))) (dvd_neg.mpr h)
      omega

theorem split_class_sequence (p : ℕ) (hp : p.Prime) :
    ∃ d : ℕ → ℤ, (∀ n, d n < 0 ∧ d n ≡ 1 [ZMOD (8 * (p : ℤ))]) ∧
      ∀ m n, n < m → ¬ IsSquare ((d m : ℚ) / (d n : ℚ)) := by
  classical
  let D := {z : ℤ // z < 0 ∧ z ≡ 1 [ZMOD (8 * (p : ℤ))]}
  have step (m : ℕ) (prev : ∀ n : ℕ, n < m → D) :
      ∃ z : D, ∀ n (h : n < m), ¬ IsSquare ((z.val : ℚ) / ((prev n h).val : ℚ)) := by
    let val : Fin m → ℚ := fun j => (prev j.val j.isLt).val
    have nz : ∀ b ∈ Finset.univ.image val, b ≠ 0 := by
      intro b hb
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      unfold val
      exact_mod_cast (prev j.val j.isLt).property.1.ne
    obtain ⟨d,hd,hmod,avoid⟩ := exists_new_split_class p hp _ nz
    refine ⟨⟨d,hd,hmod⟩, fun n h => avoid (val ⟨n,h⟩) ?_⟩
    exact Finset.mem_image_of_mem val (Finset.mem_univ _)
  choose pick hpick using step
  let seq : ℕ → D := fun n => Nat.strongRecOn n pick
  refine ⟨fun n => (seq n).val, fun n => (seq n).property, ?_⟩
  intro m n h
  have eq : seq m = pick m (fun j _ => seq j) := by
    unfold seq
    rw [Nat.strongRecOn_eq]
  change ¬ IsSquare (((seq m).val : ℚ) / ((seq n).val : ℚ))
  rw [eq]
  exact hpick m (fun j _ => seq j) n h

end Q484.Crystal
