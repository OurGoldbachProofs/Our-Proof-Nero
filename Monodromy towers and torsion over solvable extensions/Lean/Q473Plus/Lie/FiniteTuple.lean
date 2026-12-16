import Q473Plus.Lie.Quadrics
namespace Q473Plus.Lie.Greenberg

theorem finite_tuple {A K E ι τ : Type} [CommRing A] [Field K] [Field E]
    [Algebra K E] [Algebra.IsAlgebraic K E] [Fintype ι]
    (f : A →+* K) (a : τ → Option ι → Option ι → A)
    (y : ι → E) (hy : ∀ t, form (a t) ((algebraMap K E).comp f) 1 y = 0) :
    ∃ L : IntermediateField K E, FiniteDimensional K L ∧ ∃ v : ι → L,
      ∀ t, form (a t) ((algebraMap K L).comp f) 1 v = 0 := by
  let L := IntermediateField.adjoin K (Set.range y)
  let v : ι → L := fun i => ⟨y i,IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  let _ : Finite (Set.range y) := (Set.finite_range y).to_subtype
  refine ⟨L,IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral),v,fun t => ?_⟩
  let j := L.val.toRingHom
  have inj : Function.Injective j := fun _ _ h => Subtype.ext h
  apply inj
  rw [map_zero,form_map,map_one]
  exact hy t

end Q473Plus.Lie.Greenberg
