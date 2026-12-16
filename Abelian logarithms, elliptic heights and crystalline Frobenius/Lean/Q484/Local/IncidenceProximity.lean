import Q484.Local.Incidence
import Q484.Local.Proximity

namespace Q484.Local

open Finset

/-- The parameter locus of tuples with empty intersection has an increasing
open cover by loci where the degree n multiplication matrix is surjective.
Quasi-compactness yields one common degree for all tuples. -/
theorem uniform_certificate_degree {P : Type*} [TopologicalSpace P]
    (good : Set P) (hc : IsCompact good) (onto : ℕ → Set P)
    (ho : ∀ n, IsOpen (onto n)) (hm : Monotone onto)
    (he : ∀ p ∈ good, ∃ n, p ∈ onto n) : ∃ n, good ⊆ onto n := by
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover onto ho
    (fun p hp => Set.mem_iUnion.mpr (he p hp))
  refine ⟨s.sup id, ?_⟩
  intro p hp
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hs hp)
  obtain ⟨hn', hmem⟩ := Set.mem_iUnion.mp hn
  exact hm (Finset.le_sup (f := id) hn') hmem

variable {I G X K J : Type*} [Fintype I] [DecidableEq I] [DecidableEq G]

/-- Every selected tuple avoids the incidence image, also after a common
translation of the base point. X ranges over all geometric points. -/
theorem selected_empty_intersection [Fintype G] (g : ℕ) (shifts : I → G)
    (loci : ∀ S : Finset I, Finset (↥S → G)) (vanish : G → X → Prop)
    (himage : ∀ S : Finset I, S.card = g+1 → ∀ t : ↥S → G,
      (∃ x : X, ∀ i, vanish (t i) x) → t ∈ loci S)
    (havoid : shifts ∉ (powersetCard (g+1) (univ : Finset I)).biUnion
        (fun S => incidenceSamples S (loci S))) :
    ∀ S ∈ powersetCard (g+1) (univ : Finset I),
      ¬ ∃ x : X, ∀ i ∈ S, vanish (shifts i) x := by
  intro S hs he
  obtain ⟨x, hx⟩ := he
  apply havoid
  exact mem_biUnion.mpr ⟨S, hs, mem_filter.mpr ⟨mem_univ _,
    himage S (mem_powersetCard.mp hs).2 (fun i => shifts i.val)
      ⟨x, fun i => hx i.val i.property⟩⟩⟩

variable [NormedField K]

/-- The remaining geometric input is a homogeneous identity evaluated at
a maximal coordinate, with coefficient and generator bounds uniform in x.
Only tuples whose intersection is empty require this identity. -/
theorem empty_intersection_proximity (g : ℕ) (vanish : I → X → Prop)
    (hempty : ∀ S ∈ powersetCard (g+1) (univ : Finset I),
      ¬ ∃ x : X, ∀ i ∈ S, vanish i x)
    (R : Subring K) (hR : ∀ a : R, ‖(a : K)‖ ≤ 1)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (coord : X → I → R) (B C : Finset I → ℝ)
    (hc : ∀ S ∈ powersetCard (g+1) (univ : Finset I), 0 ≤ B S + C S)
    (cert : ∀ S : Finset I, S.card = g+1 → (¬ ∃ x : X, ∀ i ∈ S, vanish i x) →
      ∀ x : X, ∃ (T : Finset J) (label : J → I) (a f : J → K) (u : K),
        (∀ j ∈ T, label j ∈ S) ∧ ‖u‖ = 1 ∧ u = ∑ j ∈ T, a j * f j ∧
        (∀ j ∈ T, ‖a j‖ ≤ Real.exp (B S)) ∧
        (∀ j ∈ T, ‖f j‖ ≤ Real.exp (C S) * ‖(coord x (label j) : K)‖)) :
    ∀ x : X, (univ.filter fun i => hyperplaneDistance R hR ultra (coord x i) <
      Real.exp (-(∑ S ∈ powersetCard (g+1) (univ : Finset I), (B S + C S)))).card ≤ g := by
  intro x
  apply tuple_distance_count univ g (fun S => B S + C S)
    (fun i => hyperplaneDistance R hR ultra (coord x i)) hc
  intro S hs
  obtain ⟨T, label, a, f, u, hl, hu, he, ha, hf⟩ :=
    cert S (mem_powersetCard.mp hs).2 (hempty S hs) x
  exact certificate_distance R hR ultra S T label hl (coord x) a f u hu he _ _ ha hf

end Q484.Local
