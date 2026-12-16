import Q473Plus.Cad.DenseGenerators
import Q473Plus.Exact.WeightUniformSmall
import Q473Plus.ZarhinSpecialization
namespace Q473Plus
open Exact.Words Matrix Topology
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

theorem compact_generators (H : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) [CompactSpace H] :
    ∃ T : Finset H, Dense (Subgroup.closure (T : Set H) : Set H) := by
  let e := Fintype.equivFin I
  let r := Matrix.reindexRingEquiv ℤ_[p] e
  let f := (weightOperator p (Fintype.card I)).comp r.toRingHom
  have cr : Continuous r := by
    apply continuous_matrix
    intro i j
    exact continuous_id.matrix_elem (e.symm i) (e.symm j)
  have cf : Continuous f := (weightOperator_continuous p _).comp cr
  have fi : Function.Injective f := (weightOperator_injective p _).comp r.injective
  let ρ := (Units.map f.toMonoidHom).comp H.subtype
  have c : Continuous (fun x : H => (ρ x).val) :=
    cf.comp (Units.continuous_val.comp continuous_subtype_val)
  have inj : Function.Injective (fun x : H => (ρ x).val) :=
    fun _ _ h => Subtype.ext (Units.ext (fi h))
  have hp := (Fact.out : p.Prime).pos
  exact Cad.dense_generators (lt_of_lt_of_le (by positivity) (weight_radius p _)) ρ
    (c.isClosedEmbedding inj).isEmbedding
end Q473Plus
