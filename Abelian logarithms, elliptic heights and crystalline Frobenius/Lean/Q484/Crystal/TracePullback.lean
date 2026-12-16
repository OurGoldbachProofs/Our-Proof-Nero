import Mathlib

namespace Q484.Crystal

theorem trace_pullback {L U D P Q H : Type*} [Field L] [Field U] [Field D]
    [Algebra L U] [Algebra L D]
    (F : P → U →ₐ[L] LaurentSeries L) (o : P) (kernel : H → P)
    (G : Q → D →ₐ[L] LaurentSeries L) (t : Q) (φ : P → Q) (pull : D →ₐ[L] U)
    (e : P → ℕ) (ho : φ o = t) (hk : ∀ q, φ q = t → q ∈ Set.range kernel)
    (he : e o = 1)
    (ord : ∀ q z, (F q (pull z)).order = (e q : ℤ) * (G (φ q) z).order)
    (X Y : D) (hx : (G t X).order = -2) (hy : (G t Y).order = -3)
    (reg : ∀ q, q ≠ t → 0 ≤ (G q X).order ∧ 0 ≤ (G q Y).order) :
    (F o (pull X)).order = -2 ∧ (F o (pull Y)).order = -3 ∧
      ∀ q ∉ Set.range kernel, 0 ≤ (F q (pull X)).order ∧ 0 ≤ (F q (pull Y)).order := by
  refine ⟨by rw [ord, ho, he, Nat.cast_one, one_mul, hx],
    by rw [ord, ho, he, Nat.cast_one, one_mul, hy], ?_⟩
  intro q hq
  obtain ⟨h₁,h₂⟩ := reg (φ q) (fun h => hq (hk q h))
  rw [ord, ord]
  exact ⟨mul_nonneg (Int.natCast_nonneg _) h₁, mul_nonneg (Int.natCast_nonneg _) h₂⟩

end Q484.Crystal
