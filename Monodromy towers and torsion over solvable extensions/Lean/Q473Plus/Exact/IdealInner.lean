import Q473Plus.Exact.IdealOrbit
import Q473Plus.Exact.OrbitSelection
namespace Q473Plus.Exact
open Module Topology
variable {p : ℕ} [Fact p.Prime] {V A I J K R : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [LieRing A] [LieAlgebra ℚ_[p] A] [LieAlgebra.IsSemisimple ℚ_[p] A]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    [Finite J] [Finite K] [Fintype R] [DecidableEq R]

set_option maxHeartbeats 700000 in
theorem ideal_inner (E : A ≃ₗ[ℚ_[p]] V) (L : I → Submodule ℤ_[p] V) (Q : Submodule ℤ_[p] V)
    (full : Submodule.span ℚ_[p] (Q : Set V) = ⊤)
    (stable : ∀ x ∈ Q, ∀ i y, y ∈ L i → E ⁅E.symm x,E.symm y⁆ ∈ L i)
    (P : Submodule ℤ_[p] V) (op : (P : Set V) ∈ 𝓝 (0 : V))
    (sp : ∀ x ∈ Q, ∀ y ∈ P, E ⁅E.symm x,E.symm y⁆ ∈ P)
    (e : (R → ℤ_[p]) ≃L[ℤ_[p]] P) (dim : finrank ℚ_[p] V = Fintype.card R)
    (hc : IsCompact (P : Set V)) (coord : J → K → V → ℚ_[p])
    (cont : ∀ i j, Continuous (coord i j))
    (detect : ∀ U : LieIdeal ℚ_[p] A, IsAtom U → ∃ i, ∀ x ∈ Uᶜ, ∀ j, coord i j (E x) = 0) :
    ∃ W : Submodule ℤ_[p] V, (W : Set V) ∈ 𝓝 0 ∧
      ∀ i, L i ≤ P → (∀ j, ∃ x ∈ L i, ∃ k, ‖coord j k x‖ = 1) → W ≤ L i := by
  let F : Option I → Submodule ℤ_[p] V := fun i => i.elim P L
  have sf : ∀ x ∈ Q, ∀ i y, y ∈ F i → E ⁅E.symm x,E.symm y⁆ ∈ F i := by
    intro x hx i
    cases i with
    | none => exact sp x hx
    | some i => exact stable x hx i
  let G := ↥(preservesAll F)
  let act := fun g : G => g.val
  let v (t : G × J) (y : primitiveTuples (P : Set V) coord) : P :=
    ⟨act t.1 (y.val t.2),t.1.property none _ (y.property t.2).1⟩
  have cv (t : G × J) : Continuous (v t) :=
    ((act t.1).continuous_of_finiteDimensional.comp
      ((continuous_apply t.2).comp continuous_subtype_val)).subtype_mk _
  have gen (y : primitiveTuples (P : Set V) coord) :
      Submodule.span ℚ_[p] (Set.range fun t : G × J => act t.1 (y.val t.2)) = ⊤ := by
    let D := Submodule.span ℚ_[p] (Set.range fun t : G × J => act t.1 (y.val t.2))
    suffices h : D.comap E.toLinearMap = ⊤ by
      apply top_unique
      intro x _
      obtain ⟨z,rfl⟩ := E.surjective x
      exact (show z ∈ D.comap E.toLinearMap by rw [h];trivial)
    apply full_of_hits_atoms
    · intro x z hz
      change E z ∈ D at hz
      change E ⁅x,z⁆ ∈ D
      have hx : E x ∈ Submodule.span ℚ_[p] (Q : Set V) := by rw [full];trivial
      rw [← E.symm_apply_apply x,← E.symm_apply_apply z]
      generalize E x = u at hx ⊢
      generalize E z = w at hz ⊢
      induction hx using Submodule.span_induction with
      | mem u hu =>
        let b : G := ⟨E.toLinearMap.comp ((LieAlgebra.ad ℚ_[p] A (E.symm u)).comp
          E.symm.toLinearMap),sf u hu⟩
        change b.val w ∈ D
        unfold D at hz
        induction hz using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨⟨c,j⟩,rfl⟩ := hw
          exact Submodule.subset_span ⟨(b*c,j),rfl⟩
        | zero => simp
        | add u w _ _ hu hw => rw [map_add];exact D.add_mem hu hw
        | smul c u _ hu => rw [map_smul];exact D.smul_mem c hu
      | zero => simp
      | add u w _ _ hu hw => rw [map_add,add_lie,map_add];exact D.add_mem hu hw
      | smul c u _ hu => rw [map_smul,smul_lie,map_smul];exact D.smul_mem c hu
    intro U hU
    obtain ⟨j,hj⟩ := detect U hU
    obtain ⟨k,hk⟩ := (y.property j).2
    refine ⟨E.symm (y.val j),?_,fun h => ?_⟩
    · change E (E.symm (y.val j)) ∈ D
      rw [E.apply_symm_apply]
      exact Submodule.subset_span ⟨(1,j),rfl⟩
    have he := hj _ h k
    rw [E.apply_symm_apply] at he
    rw [he,norm_zero] at hk
    exact zero_ne_one hk
  obtain ⟨W,hw,lower⟩ := orbitSelection P op e.toLinearEquiv dim P hc coord cont
    (fun g x => act g x) (fun t y => e.symm (v t y)) (fun t => e.symm.continuous.comp (cv t))
    (fun t y => congrArg Subtype.val (e.apply_symm_apply (v t y))) gen
  exact ⟨W,hw,fun i le hit => lower _ le hit (fun g => g.property (some i))⟩
end Q473Plus.Exact
