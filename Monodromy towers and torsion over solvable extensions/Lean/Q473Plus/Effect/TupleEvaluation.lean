import Q473Plus.Effect.ChartTuple
namespace Q473Plus.Effect
variable {k S J X Ω : Type} [Field k] [Field S] [Algebra k S] [Field Ω] [Algebra k Ω]
    (A : J → Subalgebra k S) (h t : J → Sˣ)
    (i : X → J) (ev : ∀ x, A (i x) →ₐ[k] Ω)

theorem tuple_compatible (rational : X → Prop)
    (rat : ∀ x : {x // rational x}, A (i x.val) →ₐ[k] k)
    (compat : ∀ x : {x // rational x}, ∀ u, ev x.val u = algebraMap k Ω (rat x u))
    (x : {x // rational x}) (u : S × (∀ j, A j)) :
    tupleEval A (i x.val) (ev x.val) u = algebraMap k Ω (tupleEval A (i x.val) (rat x) u) :=
  compat x _

theorem tuple_faithful (j : J)
    (dense : ∀ u : A j, (∀ x, ∀ e : j = i x, ev x (e ▸ u) = 0) → u = 0)
    (d : ℤ × ℤ) (s : S × (∀ j, A j)) (hs : s ∈ tupleSpace A h t d)
    (vanish : ∀ x, tupleEval A (i x) (ev x) s = 0) : s = 0 := by
  obtain ⟨v,rfl⟩ := hs
  have e : chartTuple A h t d v j = 0 := by
    apply dense
    intro x e
    subst j
    exact vanish x
  have val := congrArg Subtype.val e
  change v.val * chartFactor h t d j = 0 at val
  have hn : chartFactor h t d j ≠ 0 := Units.ne_zero _
  have hv : v = 0 := Subtype.ext ((mul_eq_zero.mp val).resolve_right hn)
  rw [hv,map_zero]

theorem tuple_extend {l : ℕ} (H : Fin l → S × (∀ j, A j))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (a : ℕ) (s : S) (reg : ∀ j q, s * (H q).1 * (t j : S)^a ∈ A j) :
    ∃ v ∈ tupleSpace A h t (-1,a), v.1 = s := by
  have mem := chart_extend A h t (fun q => (H q).1) pivot a s reg
  exact ⟨_,⟨⟨s,mem⟩,rfl⟩,rfl⟩
end Q473Plus.Effect
