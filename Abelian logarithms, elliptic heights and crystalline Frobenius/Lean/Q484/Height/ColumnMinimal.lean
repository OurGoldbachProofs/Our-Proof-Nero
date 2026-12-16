import Q484.Division.Level
import Q484.Division.CoordinateField

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntermediateField

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
  (N : ℕ) (q : fieldRows G Ω)

noncomputable def columnMinimal : IntermediateField K Ω :=
  fixedField (markedStabilizer K Ω N q) ⊔
    fixedField (markedStabilizer K Ω N (0 : fieldRows B Ω))

theorem column_minimal_isLeast [IsGalois K Ω] :
    IsLeast {F : IntermediateField K Ω |
      (∀ y : fieldRows G Ω, N • y = N • q → ∃ x, towerPoints K F Ω G x = y) ∧
      (∀ y : fieldRows B Ω, N • y = 0 → ∃ x, towerPoints K F Ω B x = y)}
      (columnMinimal K Ω G B N q) := by
  have hG := markedField_isLeast G N q
  have hB := markedField_isLeast B N (0 : fieldRows B Ω)
  have hleft : fixedField (markedStabilizer K Ω N q) ≤ columnMinimal K Ω G B N q :=
    le_sup_left
  have hright : fixedField (markedStabilizer K Ω N (0 : fieldRows B Ω)) ≤
      columnMinimal K Ω G B N q := le_sup_right
  constructor
  · constructor
    · intro y hy
      exact (descends_iff_coordinates _ y).mpr fun z hz =>
        hleft ((descends_iff_coordinates _ y).mp (hG.1 y hy) hz)
    · intro y hy
      exact (descends_iff_coordinates _ y).mpr fun z hz =>
        hright ((descends_iff_coordinates _ y).mp (hB.1 y (by simpa using hy)) hz)
  · intro F hF
    exact sup_le (hG.2 hF.1) (hB.2 (fun y hy => hF.2 y (by simpa using hy)))

variable [CharZero K] [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
  {I J : Type} [Fintype I] [Fintype J] [NeZero N]

private theorem marked_degree
    (fixed : ∀ σ : Ω ≃ₐ[K] Ω, σ • (N • q) = N • q)
    (label : (I → ZMod N) →+ fieldRows G Ω)
    (onto : ∀ x, N • x = 0 → ∃ v, label v = x) (tors : ∀ v, N • label v = 0) :
    let F := fixedField (markedStabilizer K Ω N q)
    FiniteDimensional K F ∧ Normal K F ∧
      Module.finrank K F ≤ N ^ (Fintype.card I ^ 2 + Fintype.card I + 1) := by
  obtain ⟨hd, _, hc, hb⟩ := level_finite_normal q fixed label onto tors
  let _ := hd
  obtain ⟨hf, hn, _⟩ := markedField_of_closed_division fixed hc
  let j := IntermediateField.inclusion (markedField_le_divisionField (K := K) (Ω := Ω) (N := N) (Q := q))
  exact ⟨hf, hn, (LinearMap.finrank_le_finrank_of_injective (f := j.toLinearMap) j.injective).trans hb⟩

theorem column_minimal_degree
    (fixed : ∀ σ : Ω ≃ₐ[K] Ω, σ • (N • q) = N • q)
    (labelG : (I → ZMod N) →+ fieldRows G Ω)
    (ontoG : ∀ x, N • x = 0 → ∃ v, labelG v = x) (torsG : ∀ v, N • labelG v = 0)
    (labelB : (J → ZMod N) →+ fieldRows B Ω)
    (ontoB : ∀ x, N • x = 0 → ∃ v, labelB v = x) (torsB : ∀ v, N • labelB v = 0) :
    FiniteDimensional K (columnMinimal K Ω G B N q) ∧ Normal K (columnMinimal K Ω G B N q) ∧
    Module.finrank K (columnMinimal K Ω G B N q) ≤
      N ^ (Fintype.card I ^ 2 + Fintype.card I + 1 + (Fintype.card J ^ 2 + Fintype.card J + 1)) := by
  obtain ⟨fg, ng, bg⟩ := marked_degree K Ω G N q fixed labelG ontoG torsG
  obtain ⟨fb, nb, bb⟩ := marked_degree K Ω B N 0 (by simp) labelB ontoB torsB
  unfold columnMinimal
  rw [pow_add]
  exact ⟨inferInstance, inferInstance, (IntermediateField.finrank_sup_le _ _).trans
    (Nat.mul_le_mul bg bb)⟩

end Q484.Height
