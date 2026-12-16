import Q484.Geometry.Log

namespace Q484.Curve
open Q484.Geometry Filter Topology
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

theorem dense_positive_multiple {S : Set G} (hd : Dense S)
    (U : AddSubgroup G) (ho : IsOpen (U : Set G))
    (cover : ∀ y ∈ S, ∃ n : ℕ, 0 < n ∧ n • y ∈ U)
    (x : G) : ∃ n : ℕ, 0 < n ∧ n • x ∈ U := by
  have h : IsOpen ((fun y : G => x - y) ⁻¹' (U : Set G)) :=
    ho.preimage (continuous_const.sub continuous_id)
  have hn : (((fun y : G => x - y) ⁻¹' (U : Set G)) ∩ S).Nonempty :=
    mem_closure_iff.mp (hd x) _ h (by simp)
  obtain ⟨y,hy,hs⟩ := hn
  obtain ⟨n,hn,hny⟩ := cover y hs
  change x - y ∈ U at hy
  refine ⟨n,hn,?_⟩
  simpa only [smul_sub,sub_add_cancel] using U.add_mem (U.nsmul_mem hy n) hny

theorem dense_log_extension (L : Type*) [Field L] [CharZero L]
    {V : Type*} [AddCommGroup V] [Module L V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    {S : Set G} (hd : Dense S)
    (U : AddSubgroup G) (ho : IsOpen (U : Set G))
    (cover : ∀ y ∈ S, ∃ n : ℕ, 0 < n ∧ n • y ∈ U)
    (l : U →+ V) (hl : Continuous l) :
    ∃ f : G →+ V, Continuous f ∧ (∀ x : U, f x = l x) ∧
      ∀ g : G →+ V, (∀ x : U, g x = l x) → g = f := by
  letI : Module ℚ V := Module.compHom V (algebraMap ℚ L)
  have h := dense_positive_multiple hd U ho cover
  exact ⟨globalLog U l h, continuous_globalLog U l h ho hl,
    globalLog_apply_subgroup U l h, globalLog_unique U l h⟩

theorem dense_local_log_extension (L : Type*) [Field L] [CharZero L]
    {V : Type*} [AddCommGroup V] [Module L V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    {S : Set G} (hd : Dense S)
    (U : AddSubgroup G) (ho : IsOpen (U : Set G))
    (cover : ∀ y ∈ S, ∃ n : ℕ, 0 < n ∧ n • y ∈ U)
    (t : G → V) (hadd : ∀ x ∈ U, ∀ y ∈ U, t (x + y) = t x + t y)
    (ht : ContinuousAt t 0) :
    ∃ f : G →+ V, Continuous f ∧ (∀ x ∈ U, f x = t x) ∧
      ∀ g : G →+ V, (∀ x ∈ U, g x = t x) → g = f := by
  have hz : t 0 = 0 := by
    have he := hadd 0 U.zero_mem 0 U.zero_mem
    rw [zero_add] at he
    exact add_left_cancel ((add_zero (t 0)).trans he).symm
  let l : U →+ V :=
    { toFun := fun x => t x.val
      map_zero' := hz
      map_add' := fun x y => hadd x x.property y y.property }
  have hl : Continuous l := by
    apply continuous_of_continuousAt_zero l
    have h0 : ContinuousAt t ((0 : U).val) := ht
    exact h0.comp (continuous_subtype_val.continuousAt (x := (0 : U)))
  obtain ⟨f,hf,he,hu⟩ := dense_log_extension L hd U ho cover l hl
  exact ⟨f,hf,fun x hx => he ⟨x,hx⟩,fun g hg => hu g (fun x => hg x x.property)⟩

end Q484.Curve


