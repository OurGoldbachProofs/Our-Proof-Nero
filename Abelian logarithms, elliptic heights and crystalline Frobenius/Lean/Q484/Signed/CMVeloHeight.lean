import Q484.Signed.CMVeloLog
import Q484.Height.BernardiRegular
import Q484.Height.BernardiUniqueGlobal

namespace Q484.Signed
open Q484.Height

private theorem cm_velo_van {K : Type*} [Field K] [CharZero K] {k : ℕ} (kn : (k : K) ≠ 0) {A : Type*} [AddCommGroup A] (w : A → K)
    (hw : ∀ a b, w (a+b) + w (a-b) = 2*w a + 2*w b) (a : A) (ha : k • a = 0) :
    w a = 0 := by
  have e := bernardi_quad_nsmul w hw a k
  rw [ha,show w 0 = 0 by simpa using bernardi_quad_nsmul w hw a 0] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ kn)

theorem cm_velo_height {K G H : Type*} [Field K] [CharZero K] [AddCommGroup G] [AddCommGroup H]
    (log : K → K) (hm : ∀ a b : K, a ≠ 0 → b ≠ 0 → log (a*b) = log a + log b)
    (f : G →+ H) (x : G → ℚ) (y : H → ℚ) (u : G →+ K) (v : H →+ K)
    (l μ : K) (r : ℕ) (S : K → K) (h : G → K) (g : H → K)
    (hq : ∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B)
    (hg : BernardiNormalized (bernardiHeight log y (fun B => S (v B))) g)
    (scale : ∀ P, v (f P) = l * u P)
    (nt : ∀ P, (∀ k : ℕ, 0 < k → k • P ≠ 0) → f P ≠ 0)
    (R : G → K)
    (den : ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ P : G,
      (∀ k : ℕ, 0 < k → k • P ≠ 0) → 0 < m →
      ∃ a : ℚ, (a : K) = R (m • P) ∧
        (Nat.sqrt (y (f (m • P))).den : ℚ)^2 =
        |a| * (Nat.sqrt (x (m • P)).den : ℚ)^(2*r))
    (pull : ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ P : G, m • P ≠ 0 →
      ∃ D : K, D^2 = R (m • P) * (Nat.sqrt (x (m • P)).den : K)^(2*r) ∧
      2 * log (D / S (l * u (m • P))) = (m : K)^2 * ((r : K)*h P + l*μ*(u P)^2)) :
    ∀ P, g (f P) = (r : K)*h P + l*μ*(u P)^2 := by
  classical
  obtain ⟨q,t,ht,val⟩ := hg
  obtain ⟨n,hn,ed⟩ := den
  obtain ⟨b,hb,ep⟩ := pull
  intro P
  by_cases hp : ∀ k : ℕ, 0 < k → k • P ≠ 0
  · let m := t*(n*b)
    have pos : 0 < m := Nat.mul_pos ht (Nat.mul_pos hn hb)
    have nz := nt (m • P) (fun k hk => by
      rw [← mul_smul]; exact hp _ (Nat.mul_pos hk pos))
    obtain ⟨a,ea,hd⟩ := ed m (dvd_mul_of_dvd_right (dvd_mul_right n b) t) P hp pos
    obtain ⟨D,hD,eD⟩ := ep m (dvd_mul_of_dvd_right (dvd_mul_left b n) t) P (hp m pos)
    rw [← ea] at hD
    rw [cm_velo_log log hm hd hD,← scale] at eD
    have eq := (eq_div_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr ht.ne' : (t : K) ≠ 0))).mp
      (val ((n*b) • f P))
    rw [bernardi_quad_nsmul g q,← mul_smul,← map_nsmul] at eq
    change _ = bernardiHeight log y (fun B => S (v B)) (f (m • P)) at eq
    simp only [bernardiHeight,ite_eq_right nz,Rat.cast_natCast] at eq
    apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr pos.ne' : (m : K) ≠ 0))
    rw [← eD,← eq]
    dsimp [m]
    rw [Nat.cast_mul]
    ring
  · push Not at hp
    obtain ⟨k,hk,ek⟩ := hp
    have kn : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have eu := congrArg u ek
    rw [map_nsmul,nsmul_eq_mul,map_zero] at eu
    rw [cm_velo_van kn h hq P ek,cm_velo_van kn g q (f P) (by rw [← map_nsmul,ek,map_zero]),
      (mul_eq_zero.mp eu).resolve_left kn]
    ring
end Q484.Signed
