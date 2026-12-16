import Q484.Katz.ShortGeneral

namespace Q484.Katz
open WeierstrassCurve

variable {K : Type*} [Field K] [CharZero K]

theorem normalize_short (W : WeierstrassCurve K) (u : Kˣ) :
    ∃ (e : VariableChange K) (x y : K), e.u = u ∧ e • W = shortModel x y := by
  let r := -(W.a₂ + (W.a₁ / 2) ^ 2) / 3
  let e : VariableChange K := ⟨u, r, -W.a₁ / 2, -(W.a₃ + r * W.a₁) / 2⟩
  refine ⟨e, -4 * (e • W).a₄, -4 * (e • W).a₆, rfl, ?_⟩
  ext
  · rw [variableChange_a₁]
    dsimp [e, shortModel]
    ring
  · rw [variableChange_a₂]
    dsimp [e, r, shortModel]
    ring
  · rw [variableChange_a₃]
    dsimp [e, shortModel]
    ring
  · dsimp only [shortModel]
    ring
  · dsimp only [shortModel]
    ring

theorem normalize_algebraic (W : WeierstrassCurve K) [W.IsElliptic] (u : Kˣ)
    (h₁ : IsAlgebraic ℚ W.a₁) (h₂ : IsAlgebraic ℚ W.a₂)
    (h₃ : IsAlgebraic ℚ W.a₃) (h₄ : IsAlgebraic ℚ W.a₄)
    (h₆ : IsAlgebraic ℚ W.a₆) (hu : IsAlgebraic ℚ (u : K)) :
    ∃ (e : VariableChange K) (x y : K), e.u = u ∧ e • W = shortModel x y ∧
      IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y ∧ x ^ 3 - 27 * y ^ 2 ≠ 0 := by
  let F := algebraicClosure ℚ K
  let f : F →+* K := algebraMap F K
  let V : WeierstrassCurve F :=
    ⟨⟨_, mem_algebraicClosure_iff.mpr h₁⟩, ⟨_, mem_algebraicClosure_iff.mpr h₂⟩,
     ⟨_, mem_algebraicClosure_iff.mpr h₃⟩, ⟨_, mem_algebraicClosure_iff.mpr h₄⟩,
     ⟨_, mem_algebraicClosure_iff.mpr h₆⟩⟩
  let a : F := ⟨u, mem_algebraicClosure_iff.mpr hu⟩
  have ha : a ≠ 0 := fun h => u.ne_zero (congrArg f h)
  obtain ⟨e, x, y, he, h⟩ := normalize_short V (Units.mk0 a ha)
  have hv : V.map f = W := rfl
  have hm : e.map f • W = shortModel (f x) (f y) := by
    rw [← hv, map_variableChange, h]
    have hf : f 4 = 4 := by exact_mod_cast (map_natCast f 4)
    ext <;> simp [WeierstrassCurve.map, shortModel, map_div₀, hf]
  refine ⟨e.map f, f x, f y, ?_, hm, mem_algebraicClosure_iff.mp x.property,
    mem_algebraicClosure_iff.mp y.property, ?_⟩
  · apply Units.ext
    change f (e.u : F) = (u : K)
    rw [he]
    rfl
  · have hd := (e.map f • W).isUnit_Δ
    rwa [hm, shortModel_delta, isUnit_iff_ne_zero] at hd

end Q484.Katz
