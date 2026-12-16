import Mathlib

namespace Q484.Curve

open Module

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

private theorem cyclicDouble (x : V) : x + x = 0 := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  simpa only [add_smul, one_smul, zero_smul] using
    congrArg (fun a : ZMod 2 => a • x) h

private theorem cyclicPair {x y : V} (h : x + y = 0) : x = y :=
  add_right_cancel (h.trans (cyclicDouble y).symm)

private theorem cyclicBinary (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

-- §12, lines 4515–4518. An orbit has five distinct nonzero members.
-- A relation on three or four of them reduces to its complement.
theorem cyclicOrbitIndependent (T : V →ₗ[ZMod 2] V)
    (trace : ∀ x, x + T x + T (T x) + T (T (T x)) + T (T (T (T x))) = 0)
    {x : V} (hx : x ≠ 0) :
    LinearIndependent (ZMod 2) ![x, T x, T (T x), T (T (T x))] := by
  have s := trace x
  have cycle : T (T (T (T (T x)))) = x := by
    have hs := congrArg T s
    simp only [map_add, map_zero] at hs
    apply add_left_cancel (a := T x + T (T x) + T (T (T x)) + T (T (T (T x))))
    exact hs.trans (by rw [← s]; abel)
  have fixed : x ≠ T x := by
    intro h
    simp only [← h, cyclicDouble, zero_add] at s
    exact hx s
  have n1 : T x ≠ 0 := by intro h; simp [h] at cycle; exact hx cycle.symm
  have n2 : T (T x) ≠ 0 := by intro h; simp [h] at cycle; exact hx cycle.symm
  have n3 : T (T (T x)) ≠ 0 := by intro h; simp [h] at cycle; exact hx cycle.symm
  have n4 : T (T (T (T x))) ≠ 0 := by intro h; simp [h] at cycle; exact hx cycle.symm
  have d02 : x ≠ T (T x) := by
    intro h
    have h4 : T (T (T (T x))) = x := by rw [← h, ← h]
    rw [h4] at cycle
    exact fixed cycle.symm
  have d03 : x ≠ T (T (T x)) := by
    intro h
    rw [← h] at cycle
    exact d02 cycle.symm
  have d04 : x ≠ T (T (T (T x))) := by
    intro h
    rw [← h] at cycle
    exact fixed cycle.symm
  have inj : Function.Injective T := by
    intro u v he
    have hu := trace u
    rw [he] at hu
    exact add_right_cancel (add_right_cancel (add_right_cancel
      (add_right_cancel (hu.trans (trace v).symm))))
  have d12 := mt (@inj x (T x)) fixed
  have d13 := mt (@inj x (T (T x))) d02
  have d14 := mt (@inj x (T (T (T x)))) d03
  have d23 := mt (@inj (T x) (T (T x))) d12
  have d24 := mt (@inj (T x) (T (T (T x)))) d13
  have d34 := mt (@inj (T (T x)) (T (T (T x)))) d23
  have t012 : x + T x + T (T x) ≠ 0 := by
    intro h
    rw [h, zero_add] at s
    exact d34 (cyclicPair s)
  have t013 : x + T x + T (T (T x)) ≠ 0 := by
    intro h
    apply d24
    apply cyclicPair
    calc
      _ = x + T x + T (T (T x)) + T (T x) + T (T (T (T x))) := by rw [h, zero_add]
      _ = 0 := by convert s using 1; abel
  have t023 : x + T (T x) + T (T (T x)) ≠ 0 := by
    intro h
    apply d14
    apply cyclicPair
    calc
      _ = x + T (T x) + T (T (T x)) + T x + T (T (T (T x))) := by rw [h, zero_add]
      _ = 0 := by convert s using 1; abel
  have t123 : T x + T (T x) + T (T (T x)) ≠ 0 := by
    intro h
    apply d04
    apply cyclicPair
    calc
      _ = T x + T (T x) + T (T (T x)) + x + T (T (T (T x))) := by rw [h, zero_add]
      _ = 0 := by convert s using 1; abel
  have all4 : x + T x + T (T x) + T (T (T x)) ≠ 0 := by
    intro h
    rw [h, zero_add] at s
    exact n4 s
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_four] at hg
  change g 0 • x + g 1 • T x + g 2 • T (T x) + g 3 • T (T (T x)) = 0 at hg
  rcases cyclicBinary (g 0) with a | a <;>
    rcases cyclicBinary (g 1) with b | b <;>
    rcases cyclicBinary (g 2) with c | c <;>
    rcases cyclicBinary (g 3) with d | d <;>
    simp only [a, b, c, d, zero_smul, one_smul, zero_add, add_zero] at hg
  · intro i; fin_cases i <;> assumption
  all_goals
    exfalso
    first
    | exact n3 hg
    | exact n2 hg
    | exact n1 hg
    | exact hx hg
    | exact d23 (cyclicPair hg)
    | exact d13 (cyclicPair hg)
    | exact d12 (cyclicPair hg)
    | exact d03 (cyclicPair hg)
    | exact d02 (cyclicPair hg)
    | exact fixed (cyclicPair hg)
    | exact t123 hg
    | exact t023 hg
    | exact t013 hg
    | exact t012 hg
    | exact all4 hg

theorem cyclicIrreducible [FiniteDimensional (ZMod 2) V]
    (dim : finrank (ZMod 2) V = 4) (T : V →ₗ[ZMod 2] V)
    (trace : ∀ x, x + T x + T (T x) + T (T (T x)) + T (T (T (T x))) = 0)
    (U : Submodule (ZMod 2) V) (stable : ∀ x ∈ U, T x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases h : U = ⊥
  · exact Or.inl h
  right
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have li := cyclicOrbitIndependent T trace hn
  have sp := li.span_eq_top_of_card_eq_finrank (by simp [dim])
  apply top_unique
  rw [← sp]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hx
  · exact stable _ hx
  · exact stable _ (stable _ hx)
  · exact stable _ (stable _ (stable _ hx))

-- §12, lines 4562–4564. Stability of the kernel follows from equivariance.
theorem cyclicProjectionInjective [FiniteDimensional (ZMod 2) V]
    (dim : finrank (ZMod 2) V = 4) (T : V →ₗ[ZMod 2] V)
    (trace : ∀ x, x + T x + T (T x) + T (T (T x)) + T (T (T (T x))) = 0)
    (f : V →ₗ[ZMod 2] W) (stable : ∀ x, f x = 0 → f (T x) = 0)
    (nonzero : f ≠ 0) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot]
  exact (cyclicIrreducible dim T trace (LinearMap.ker f) stable).resolve_right
    (fun h => nonzero (LinearMap.ker_eq_top.mp h))

end Q484.Curve

