import Mathlib

namespace Q484.Curve
open scoped Classical
variable {R σ : Type*} [Ring R] [IsSimpleRing R]

private theorem centralIdempotentOne (x : R) (hx : x ≠ 0) (he : x*x = x)
    (hc : ∀ y, x*y = y*x) : x = 1 := by
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' {y | y*x = y}
    (zero_mul x) (fun {a b} ha hb => (add_mul a b x).trans (congrArg₂ (· + ·) ha hb))
    (fun {a} ha => (neg_mul a x).trans (congrArg Neg.neg ha))
    (fun {a b} hb => (mul_assoc a b x).trans (congrArg (a * ·) hb))
    (fun {a b} ha => by
      change a*b*x = a*b
      change a*x = a at ha
      rw [mul_assoc,← hc b,← mul_assoc,ha])
  have hi (y) : y ∈ I ↔ y*x = y := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  simpa using (hi 1).mp (IsSimpleRing.one_mem_of_ne_zero_mem I hx ((hi x).mpr he))

private theorem ringBlockOne (f : (σ → R) ≃+* (σ → R)) (s t : σ)
    (h : f (Pi.single s 1) t ≠ 0) : f (Pi.single s 1) t = 1 := by
  apply centralIdempotentOne _ h
  · have he : (Pi.single s 1 : σ → R) * Pi.single s 1 = Pi.single s 1 := by
      funext i
      by_cases hi : i = s <;> simp [Pi.single_apply,hi]
    exact congrFun ((map_mul f _ _).symm.trans (congrArg f he)) t
  · intro y
    obtain ⟨w,hw⟩ := f.surjective (fun _ => y)
    have he : (Pi.single s 1 : σ → R) * w = w * Pi.single s 1 := by
      funext i
      by_cases hi : i = s <;> simp [Pi.single_apply,hi]
    have e := congrArg f he
    rw [map_mul,map_mul,hw] at e
    exact congrFun e t

theorem ringBlockPermutes (f : (σ → R) ≃+* (σ → R)) (t : σ) :
    ∃ s : σ, f (Pi.single s 1) = Pi.single t 1 := by
  let Q := f.symm (Pi.single t 1)
  have h : Q ≠ 0 := by
    intro hz
    have e : (Pi.single t 1 : σ → R) = 0 := by
      rw [← f.apply_symm_apply (Pi.single t 1),show f.symm (Pi.single t 1) = 0 from hz,map_zero]
    simpa using congrFun e t
  obtain ⟨s,hs⟩ : ∃ s, Q s ≠ 0 := by
    by_contra! he
    exact h (funext he)
  have hq : Q s = 1 := ringBlockOne f.symm t s hs
  have he : Q * Pi.single s 1 = Pi.single s 1 := by
    funext i
    by_cases hi : i = s <;> simp [Pi.single_apply,hi,hq]
  have hP : Pi.single t 1 * f (Pi.single s 1) = f (Pi.single s 1) := by
    simpa only [map_mul,Q,RingEquiv.apply_symm_apply] using congrArg f he
  have he' (i : σ) (hi : i ≠ t) : f (Pi.single s 1) i = 0 := by
    simpa [Pi.single_apply,hi] using (congrFun hP i).symm
  have hn : f (Pi.single s 1) t ≠ 0 := by
    intro hz
    have eq : f (Pi.single s 1) = f 0 := by
      rw [map_zero]
      funext i
      by_cases hi : i = t
      · subst i; exact hz
      exact he' i hi
    simpa using congrFun (f.injective eq) s
  refine ⟨s,?_⟩
  funext i
  by_cases hi : i = t
  · subst i; simpa using ringBlockOne f s t hn
  simpa [Pi.single_apply,hi] using he' i hi

end Q484.Curve
