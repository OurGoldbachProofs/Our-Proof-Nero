import Q473Plus.Effect.GenericBigThreshold
namespace Q473Plus.Effect
open scoped Pointwise
variable {k S J X Ω : Type} [Field k] [Field S] [Algebra k S] [Field Ω] [Algebra k Ω]
    (A : J → Subalgebra k S) (h t : J → Sˣ)


def chartTuple (d : ℤ × ℤ) (s : chartSpace A h t d) (j : J) : A j :=
  ⟨s.val * chartFactor h t d j,s.property j⟩

def tupleMap (d : ℤ × ℤ) : chartSpace A h t d →ₗ[k] S × (∀ j, A j) where
  toFun s := (s.val,chartTuple A h t d s)
  map_add' s u := by
    apply Prod.ext
    · rfl
    funext x
    apply Subtype.ext
    exact add_mul _ _ _
  map_smul' c s := by
    apply Prod.ext
    · rfl
    funext x
    apply Subtype.ext
    exact smul_mul_assoc _ _ _

def tupleSpace (d : ℤ × ℤ) := LinearMap.range (tupleMap A h t d)

theorem tuple_generic (d : ℤ × ℤ) :
    (tupleSpace A h t d).map (AlgHom.fst k S (∀ j, A j)).toLinearMap = chartSpace A h t d := by
  ext s
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact u.property
  · intro hs
    exact ⟨_,⟨⟨s,hs⟩,rfl⟩,rfl⟩

theorem tuple_mul (d e : ℤ × ℤ) :
    tupleSpace A h t d * tupleSpace A h t e ≤ tupleSpace A h t (d+e) := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨s,rfl⟩ _ ⟨u,rfl⟩
  refine ⟨⟨s.val*u.val,chart_mul A h t d e (Submodule.mul_mem_mul s.property u.property)⟩,?_⟩
  apply Prod.ext
  · rfl
  funext x
  apply Subtype.ext
  change s.val * u.val * chartFactor h t (d+e) x = _
  rw [factor_add,mul_mul_mul_comm]
  rfl
theorem tuple_one : (1 : S × (∀ j, A j)) ∈ tupleSpace A h t (0,0) := by
  refine ⟨⟨1,chart_one A h t⟩,?_⟩
  apply Prod.ext
  · rfl
  funext j
  apply Subtype.ext
  change (1 : S) * chartFactor h t (0,0) j = 1
  simp [chartFactor]

theorem tuple_injective (d : ℤ × ℤ) :
    Set.InjOn (AlgHom.fst k S (∀ j, A j)) (tupleSpace A h t d) := by
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ e
  exact congrArg (tupleMap A h t d) (Subtype.ext e)

def tupleEval (j : J) (v : A j →ₐ[k] Ω) : S × (∀ j, A j) →ₐ[k] Ω :=
  v.comp ((Pi.evalAlgHom k (fun j => A j) j).comp (AlgHom.snd k S (∀ j, A j)))
end Q473Plus.Effect
