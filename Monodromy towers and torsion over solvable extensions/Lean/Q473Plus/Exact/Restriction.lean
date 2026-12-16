import Mathlib

namespace Q473Plus.Exact
variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (ρ : G →* Module.End K V)

def stableUnder (H : Subgroup G) (W : Submodule K V) : Prop :=
  ∀ g ∈ H, W.map (ρ g) ≤ W

def simpleUnder (H : Subgroup G) (W : Submodule K V) : Prop :=
  W ≠ ⊥ ∧ stableUnder ρ H W ∧
    ∀ U ≤ W, U ≠ ⊥ → stableUnder ρ H U → W ≤ U

theorem translateMul (g h : G) (U : Submodule K V) :
    (U.map (ρ h)).map (ρ g) = U.map (ρ (g*h)) := by
  rw [map_mul]
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨ρ h y,⟨y,hy,rfl⟩,rfl⟩

theorem translateOne (U : Submodule K V) : U.map (ρ 1) = U := by
  rw [map_one]
  exact Submodule.map_id _

theorem stableTranslate {H : Subgroup G} [norm : H.Normal] {U : Submodule K V}
    (hu : stableUnder ρ H U) (g : G) : stableUnder ρ H (U.map (ρ g)) := by
  intro h hh
  have he := Submodule.map_mono (f := ρ g)
    (hu (g⁻¹*h*(g⁻¹)⁻¹) (norm.conj_mem h hh g⁻¹))
  rw [translateMul, inv_inv, ← mul_assoc g, ← mul_assoc g, mul_inv_cancel, one_mul] at he
  rw [translateMul]
  exact he

theorem simpleTranslate {H : Subgroup G} [H.Normal] {U : Submodule K V}
    (hu : simpleUnder ρ H U) (g : G) : simpleUnder ρ H (U.map (ρ g)) := by
  have nonzero (W : Submodule K V) (hw : W ≠ ⊥) (k : G) : W.map (ρ k) ≠ ⊥ := by
    intro eq
    have h := congrArg (Submodule.map (ρ k⁻¹)) eq
    rw [translateMul, inv_mul_cancel, translateOne, Submodule.map_bot] at h
    exact hw h
  refine ⟨nonzero U hu.1 g, stableTranslate ρ hu.2.1 g, ?_⟩
  intro W hw hn hs
  have le := Submodule.map_mono (f := ρ g⁻¹) hw
  rw [translateMul, inv_mul_cancel, translateOne] at le
  have h := Submodule.map_mono (f := ρ g)
    (hu.2.2 _ le (nonzero W hn g⁻¹) (stableTranslate ρ hs g⁻¹))
  rw [translateMul, mul_inv_cancel, translateOne] at h
  exact h

theorem restrictionOrbit [FiniteDimensional K V] (H : Subgroup G) [H.Normal]
    (W : Submodule K V) (hw : simpleUnder ρ ⊤ W) :
    ∃ U : Submodule K V, (∀ g, simpleUnder ρ H (U.map (ρ g))) ∧
      W = ⨆ g, U.map (ρ g) := by
  let P := fun U : Submodule K V => U ≤ W ∧ U ≠ ⊥ ∧ stableUnder ρ H U
  have hP : P W := ⟨le_rfl,hw.1,fun g _ => hw.2.1 g trivial⟩
  obtain ⟨U,⟨le,hn,hs⟩,minimal⟩ := exists_minimal_of_wellFoundedLT P ⟨W,hP⟩
  have simple : simpleUnder ρ H U := ⟨hn,hs,fun T ht ne st =>
    minimal ⟨ht.trans le,ne,st⟩ ht⟩
  refine ⟨U,simpleTranslate ρ simple,?_⟩
  have below : (⨆ g, U.map (ρ g)) ≤ W :=
    iSup_le fun g => (Submodule.map_mono le).trans (hw.2.1 g trivial)
  apply le_antisymm _ below
  apply hw.2.2 _ below
  · intro eq
    have h : U.map (ρ 1) ≤ ⨆ g, U.map (ρ g) := le_iSup (fun g : G => U.map (ρ g)) 1
    rw [translateOne,eq] at h
    exact hn (le_bot_iff.mp h)
  · intro g _
    rw [Submodule.map_iSup]
    refine iSup_le fun h => ?_
    rw [translateMul]
    exact le_iSup (fun k : G => U.map (ρ k)) (g*h)

end Q473Plus.Exact


