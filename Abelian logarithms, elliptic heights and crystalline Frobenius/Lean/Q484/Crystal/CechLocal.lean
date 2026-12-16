import Mathlib

namespace Q484.Crystal

variable {R : Type*} [CommRing R]

private lemma cech_fraction (f : R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.Away f S] (x : S) :
    ∃ (n : ℕ) (a : R), x * algebraMap R S (f^n) = algebraMap R S a := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers f) x
  obtain ⟨n, hn⟩ := s.property
  change f^n = (s : R) at hn
  exact ⟨n, a, by rw [hn]; exact hs⟩

private lemma cech_clear (f : R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.Away f S] {a b : R} (h : algebraMap R S a = algebraMap R S b) :
    ∃ n : ℕ, f^n * a = f^n * b := by
  obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) S).mp h
  obtain ⟨n, hn⟩ := s.property
  change f^n = (s : R) at hn
  exact ⟨n, by rw [hn]; exact hs⟩

universe u
variable {A B T : Type u} [CommRing A] [CommRing B] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R T]

lemma cech_injective (f g : R) (h : IsCoprime f g)
    [IsLocalization.Away f A] [IsLocalization.Away g B]
    {a b : R} (ha : algebraMap R A a = algebraMap R A b)
    (hb : algebraMap R B a = algebraMap R B b) : a = b := by
  obtain ⟨n, hn⟩ := cech_clear f A ha
  obtain ⟨m, hm⟩ := cech_clear g B hb
  obtain ⟨u,v,hu⟩ := (show IsCoprime (f^n) (g^m) from h.pow)
  linear_combination u * hn + v * hm + (b-a) * hu

theorem cech_glue (f g : R) (h : IsCoprime f g)
    [IsLocalization.Away f A] [IsLocalization.Away g B]
    [IsLocalization.Away (f*g) T] (l : A →ₐ[R] T) (r : B →ₐ[R] T)
    (x : A) (y : B) (he : l x = r y) :
    ∃! a : R, algebraMap R A a = x ∧ algebraMap R B a = y := by
  obtain ⟨n,a,ha⟩ := cech_fraction f A x
  obtain ⟨m,b,hb⟩ := cech_fraction g B y
  have heq : algebraMap R T (a*g^m) = algebraMap R T (b*f^n) := by
    have hl := congrArg l ha
    have hr := congrArg r hb
    rw [map_mul, l.commutes, l.commutes, he] at hl
    rw [map_mul, r.commutes, r.commutes] at hr
    rw [map_mul, map_mul, ← hl, ← hr]
    ring
  obtain ⟨k,hk⟩ := cech_clear (f*g) T heq
  rw [mul_pow] at hk
  obtain ⟨u,v,hu⟩ := (show IsCoprime (f^(n+k)) (g^(m+k)) from h.pow)
  let c := u*(a*f^k) + v*(b*g^k)
  have hc : c * f^(n+k) = a*f^k := by
    unfold c
    simp only [pow_add] at hu ⊢
    linear_combination a*f^k * hu - v * hk
  have hd : c * g^(m+k) = b*g^k := by
    unfold c
    simp only [pow_add] at hu ⊢
    linear_combination b*g^k * hu + u * hk
  have aux (S : Type u) [CommRing S] [Algebra R S] (s : R)
      [IsLocalization.Away s S] (z : S) (d : R) (j : ℕ)
      (hz : z * algebraMap R S (s^j) = algebraMap R S d)
      (hw : c * s^(j+k) = d*s^k) : algebraMap R S c = z := by
    have hs := IsLocalization.map_units S (⟨s^(j+k), j+k, rfl⟩ : Submonoid.powers s)
    change IsUnit (algebraMap R S (s^(j+k))) at hs
    apply hs.mul_left_inj.mp
    rw [← map_mul, hw, map_mul, ← hz, pow_add, map_mul, mul_assoc]
  have hx := aux A f x a n ha hc
  have hy := aux B g y b m hb hd
  exact ⟨c, ⟨hx,hy⟩, fun _ hz =>
    cech_injective f g h (hz.1.trans hx.symm) (hz.2.trans hy.symm)⟩

theorem cech_surjective (f g : R) (h : IsCoprime f g)
    [IsLocalization.Away f A] [IsLocalization.Away g B]
    [IsLocalization.Away (f*g) T] (l : A →ₐ[R] T) (r : B →ₐ[R] T)
    (z : T) : ∃ (x : A) (y : B), l x - r y = z := by
  obtain ⟨n,a,ha⟩ := cech_fraction (f*g) T z
  obtain ⟨u,v,hu⟩ := (show IsCoprime (f^n) (g^n) from h.pow)
  have aux (S : Type u) [CommRing S] [Algebra R S] (s : R)
      [IsLocalization.Away s S] (d : R) :
      ∃ x : S, x * algebraMap R S (s^n) = algebraMap R S d := by
    obtain ⟨w,hw⟩ := IsLocalization.map_units S
      (⟨s^n,n,rfl⟩ : Submonoid.powers s)
    change (w : S) = algebraMap R S (s^n) at hw
    exact ⟨algebraMap R S d * ↑(w⁻¹), by rw [← hw, mul_assoc]; simp⟩
  obtain ⟨x,hx⟩ := aux A f (a*v)
  obtain ⟨y,hy⟩ := aux B g (a*u)
  refine ⟨x, -y, ?_⟩
  have hs := IsLocalization.map_units T (⟨(f*g)^n,n,rfl⟩ : Submonoid.powers (f*g))
  change IsUnit (algebraMap R T ((f*g)^n)) at hs
  apply hs.mul_left_inj.mp
  have hl := congrArg l hx
  have hr := congrArg r hy
  rw [map_mul, l.commutes, l.commutes] at hl
  rw [map_mul, r.commutes, r.commutes] at hr
  rw [ha, map_neg, sub_neg_eq_add, mul_pow, map_mul]
  calc
    _ = (l x * algebraMap R T (f^n)) * algebraMap R T (g^n) +
        (r y * algebraMap R T (g^n)) * algebraMap R T (f^n) := by ring
    _ = _ := by
      rw [hl, hr, ← map_mul, ← map_mul, ← map_add]
      congr 1
      linear_combination a * hu

end Q484.Crystal


