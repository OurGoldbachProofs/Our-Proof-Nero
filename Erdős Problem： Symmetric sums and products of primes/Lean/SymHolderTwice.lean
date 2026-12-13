import Mathlib

open MeasureTheory
namespace SymHolder

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

theorem twice_cover {α : K} (hd : DenseRange (fun n : ℤ => n • α)) (x : K) :
    (∃ y, y+y = x) ∨ (∃ y, y+y+α = x) := by
  have c : IsClosed (Set.range (fun y : K => y+y) ∪ Set.range (fun y : K => y+y+α)) :=
    (isCompact_range (by fun_prop)).isClosed.union (isCompact_range (by fun_prop)).isClosed
  apply closure_minimal _ c (hd x)
  rintro _ ⟨n,rfl⟩
  rcases Int.even_or_odd n with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · exact Or.inl ⟨m • α, (add_smul _ _ _).symm⟩
  · exact Or.inr ⟨m • α, by simp [add_smul, two_mul]⟩

theorem twice_le (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {α : K} (hd : DenseRange (fun n : ℤ => n • α)) (z : K) {A : Set K} (hA : MeasurableSet A) :
    μ {x | x+x-z ∈ A} ≤ 2 * μ A := by
  let f (b x : K) := x + x - z + b
  have mf (b : K) : Measurable (f b) := by unfold f; fun_prop
  let ν := μ.map (f 0) + μ.map (f α)
  have tr (a b y d : K) (h : a+b=y+y+d) :
      (μ.map (f b)).map (a + ·) = μ.map (f d) := by
    rw [Measure.map_map (by fun_prop) (mf b)]
    have eq : (a + ·) ∘ f b = f d ∘ (y + ·) := by
      funext x
      simp only [Function.comp_apply,f]
      calc
        _ = (x+x-z)+(a+b) := by abel
        _ = _ := by rw [h]; abel
    rw [eq, ← Measure.map_map (mf d) (by fun_prop), map_add_left_eq_self]
  haveI : ν.IsAddLeftInvariant := by
    constructor
    intro a
    unfold ν
    rw [Measure.map_add _ _ (by fun_prop)]
    rcases twice_cover hd a with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · rw [tr (y+y) 0 y 0 rfl,tr (y+y) α y α rfl]
    · rw [tr (y+y+α) 0 y α (by abel),tr (y+y+α) α (y+α) 0 (by abel),add_comm]
  have univ : ν Set.univ = 2 := by
    simp [ν,Measure.map_apply (mf _),one_add_one_eq_two]
  have scale := Measure.isAddInvariant_eq_smul_of_compactSpace ν μ
  have prop (s : Set K) : ν s = ν Set.univ * μ s := by
    conv_lhs => rw [scale]
    conv_rhs => lhs; rw [scale]
    simp [Measure.smul_apply]
  rw [← univ, ← prop]
  unfold ν
  rw [Measure.add_apply,Measure.map_apply (mf 0) hA]
  simpa [f,Set.preimage] using le_add_self ((μ.map (f α)) A) (μ ((f 0) ⁻¹' A))
#print axioms twice_le
end SymHolder
