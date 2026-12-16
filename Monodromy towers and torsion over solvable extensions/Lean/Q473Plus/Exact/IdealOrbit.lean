import Q473Plus.Exact.OrbitIdeal
namespace Q473Plus.Exact
open Module
variable {p : ℕ} [Fact p.Prime] {V I : Type*} [LieRing V] [LieAlgebra ℚ_[p] V]
    [LieAlgebra.IsSemisimple ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]

def preservesAll {W : Type*} [AddCommGroup W] [Module ℚ_[p] W] [Module ℤ_[p] W] (L : I → Submodule ℤ_[p] W) : Submonoid (Module.End ℚ_[p] W) where
  carrier := {f | ∀ i x, x ∈ L i → f x ∈ L i}
  one_mem' := fun _ _ h => h
  mul_mem' := fun {f g} hf hg i x hx => hf i _ (hg i x hx)

theorem ideal_orbit {J : Type*} (L : I → Submodule ℤ_[p] V)
    (P : Submodule ℤ_[p] V) (full : Submodule.span ℚ_[p] (P : Set V) = ⊤)
    (stable : ∀ x ∈ P, ∀ i y, y ∈ L i → ⁅x,y⁆ ∈ L i)
    (v : J → V) (hit : ∀ U : LieIdeal ℚ_[p] V, IsAtom U → ∃ j, v j ∉ Uᶜ) :
    Submodule.span ℚ_[p] (Set.range fun t : ↥(preservesAll L) × J => t.1.val (v t.2)) = ⊤ := by
  let D := Submodule.span ℚ_[p] (Set.range fun t : ↥(preservesAll L) × J => t.1.val (v t.2))
  apply full_of_hits_atoms
  · intro x y hy
    have h : x ∈ Submodule.span ℚ_[p] (P : Set V) := by rw [full];trivial
    induction h using Submodule.span_induction with
    | mem x hx =>
      let a : ↥(preservesAll L) := ⟨LieAlgebra.ad ℚ_[p] V x,stable x hx⟩
      change a.val y ∈ D
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨⟨b,j⟩,rfl⟩ := hy
        exact Submodule.subset_span ⟨(a*b,j),rfl⟩
      | zero => simp
      | add u w _ _ hu hw => rw [map_add];exact D.add_mem hu hw
      | smul c u _ hu => rw [map_smul];exact D.smul_mem c hu
    | zero => simp
    | add u w _ _ hu hw => rw [add_lie];exact D.add_mem hu hw
    | smul c u _ hu => rw [smul_lie];exact D.smul_mem c hu
  · intro U hU
    obtain ⟨j,hj⟩ := hit U hU
    exact ⟨v j,Submodule.subset_span ⟨(1,j),rfl⟩,hj⟩
end Q473Plus.Exact
