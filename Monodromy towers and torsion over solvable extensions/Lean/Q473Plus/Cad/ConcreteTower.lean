import Q473Plus.Cad.TowerLang
import Q473Plus.Cad.ReductionTopology
import Q473Plus.CompactGenerators
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {R X : Type*} [CommRing R] [Nontrivial R]
  {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
  (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) [CompactSpace G]

open Q473Plus.Exact.Words Matrix
theorem concrete_tower_lang
    (D : Subgroup G) (hd : IsClosed (D : Set G))
    (L : X → Subgroup G) (hc : ∀ x, IsClosed (L x : Set G))
    (hs : ∀ x (g : G), ∃ y ∈ L x, y⁻¹ * g ∈ D)
    (Z : ℕ → Set X) (hz : Monotone Z)
    (lang : Uniform) (t : Set k) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    (base : X → R →+* k)
    (hzr : ∀ r : R, r ≠ 0 → ∃ n, ∀ x, base x r = 0 → x ∈ Z n)
    (cover : ∀ T : ℕ → Subgroup G, Antitone T →
      (∀ j, IsClosed (T j : Set G)) → (∀ j, (T j).FiniteIndex) →
      (∀ j, ∀ g : G, ∃ y ∈ T j, y⁻¹ * g ∈ D) →
      Tendsto (fun j => ((T j).comap D.subtype).index) atTop atTop →
      ∃ (j N σ : ℕ) (Y : Set (Fin N → k)) (S : Type) (_ : CommRing S)
        (_ : IsDomain S) (_ : Algebra R S) (_ : Module.Finite R S)
        (q : MvPolynomial (Fin N) k →+* S) (ev : (Fin N → k) → S →+* k),
        N ≤ σ ∧ Module.rank (IntermediateField.adjoin ℚ t) K ≤ σ ∧
        CutOutInWeight σ Y ∧ (∃ e, Dominates e Y) ∧
        (∀ y ∈ Y, ∀ P, ev y (q P) = eval y P) ∧
        ∀ x, L x ≤ T j → ∃ y ∈ points (K : Set k) Y,
          ∀ r, ev y (algebraMap R S r) = base x r) :
    ∃ n, (∀ x ∉ Z n, IsOpen (L x : Set G) ∧ (L x).index ≤ n) ∧
      (L '' (Z n)ᶜ).Finite := by
  let e := Fintype.equivFin I
  let r := Matrix.reindexRingEquiv ℤ_[p] e
  let f := (weightOperator p (Fintype.card I)).comp r.toRingHom
  have cr : Continuous r := by
    apply continuous_matrix
    intro i j
    exact continuous_id.matrix_elem (e.symm i) (e.symm j)
  have cf : Continuous f := (weightOperator_continuous p _).comp cr
  have fi : Function.Injective f := (weightOperator_injective p _).comp r.injective
  let ρ := (Units.map f.toMonoidHom).comp G.subtype
  have c : Continuous (fun x : G => (ρ x).val) :=
    cf.comp (Units.continuous_val.comp continuous_subtype_val)
  have inj : Function.Injective (fun x : G => (ρ x).val) :=
    fun _ _ h => Subtype.ext (Units.ext (fi h))
  have hp := (Fact.out : p.Prime).pos
  exact tower_lang (lt_of_lt_of_le (by positivity) (weight_radius p _)) ρ
    (c.isClosedEmbedding inj).isEmbedding (reduceAt G) (reduceAt_closed G)
    (reduceAt_anti G) (reduceAt_sep G) (reduceAt_power G) D hd L hc hs Z hz
    lang t ht K base hzr cover
end Q473Plus.Cad
