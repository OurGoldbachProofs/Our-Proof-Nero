import Mathlib
namespace Q473Plus.Lie.Greenberg
open MvPolynomial
variable {V : Type*} [CommRing V]

def cut (t : V) : Ideal V := ⨅ n : ℕ, Ideal.span {t^n}

theorem mem_cut {t a : V} : a ∈ cut t ↔ ∀ n : ℕ, t^n ∣ a := by
  simp only [cut,Ideal.mem_iInf,Ideal.mem_span_singleton]

theorem cut_prime [IsDomain V] [ValuationRing V] {t : V}
    (ht : t ≠ 0) (hu : ¬ IsUnit t) : (cut t).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨?_,?_⟩
  · intro e
    have h : (1 : V) ∈ cut t := by rw [e]; trivial
    exact hu (isUnit_of_dvd_one (by simpa using mem_cut.mp h 1))
  intro a b hab
  by_cases ha : a ∈ cut t
  · exact Or.inl ha
  right
  rw [mem_cut] at ha hab ⊢
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  obtain ⟨c,hc | hc⟩ := PreValuationRing.cond a (t^i)
  · intro j
    obtain ⟨z,hz⟩ := hab (i+j)
    refine ⟨c*z,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero i ht)
    calc
      t^i * b = c * (a*b) := by rw [← hc]; ring
      _ = t^i * (t^j * (c*z)) := by rw [hz,pow_add]; ring
  · exact (hi ⟨c,hc.symm⟩).elim

theorem cut_charZero {t : V} (bounds : ∀ m : ℕ, 0 < m → ¬ t^(m+1) ∣ (m : V)) :
    CharZero (V ⧸ cut t) := by
  apply charZero_of_inj_zero
  intro m hm
  by_contra ne
  have h : (m : V) ∈ cut t := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast,hm])
  exact bounds m (Nat.pos_of_ne_zero ne) (mem_cut.mp h (m+1))

def MoretBailly (V : Type*) [CommRing V] [IsDomain V] [ValuationRing V]
    [HenselianLocalRing V] : Prop :=
  ∀ P : Ideal V, P.IsPrime → CharZero (V ⧸ P) →
    ∃ s : (V ⧸ P) →+* V, ∀ z, Ideal.Quotient.mk P (s z) = z

theorem section_lift {I : Type*} [IsDomain V] [ValuationRing V] [HenselianLocalRing V]
    (mb : MoretBailly V) {t : V} (ht : t ≠ 0) (hu : ¬ IsUnit t)
    (bounds : ∀ m : ℕ, 0 < m → ¬ t^(m+1) ∣ (m : V))
    (F : Set (MvPolynomial I ℤ)) (x : I → V)
    (deep : ∀ f ∈ F, ∀ n : ℕ, t^n ∣ eval₂Hom (Int.castRingHom V) x f) :
    ∃ y : I → V, (∀ i, t ∣ y i - x i) ∧
      ∀ f ∈ F, eval₂Hom (Int.castRingHom V) y f = 0 := by
  obtain ⟨s,hs⟩ := mb (cut t) (cut_prime ht hu) (cut_charZero bounds)
  let π := Ideal.Quotient.mk (cut t)
  let r := s.comp π
  refine ⟨fun i => r (x i),?_,?_⟩
  · intro i
    have h : r (x i) - x i ∈ cut t := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub]
      exact sub_eq_zero.mpr (hs _)
    simpa using mem_cut.mp h 1
  · intro f hf
    have h : π (eval₂Hom (Int.castRingHom V) x f) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (mem_cut.mpr (deep f hf))
    have e : r (eval₂Hom (Int.castRingHom V) x f) = 0 := by
      change s (π _) = 0
      rw [h,map_zero]
    rw [map_eval₂Hom,show r.comp (Int.castRingHom V) = Int.castRingHom V from
      Subsingleton.elim _ _] at e
    exact e
end Q473Plus.Lie.Greenberg
