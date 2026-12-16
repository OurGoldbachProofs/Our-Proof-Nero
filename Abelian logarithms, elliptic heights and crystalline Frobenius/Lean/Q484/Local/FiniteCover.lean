import Q484.Local.IncidenceProximity
import Q484.Local.SelectedProduct

namespace Q484.Local
open Finset
open scoped Classical

variable {I J A X Y H K : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]

theorem product_empty_intersection (g : ℕ) (f : I → J → A)
    (loci : ∀ S : Finset I, J → Finset (↥S → A))
    (vanish : J → A → X → Prop)
    (himage : ∀ S : Finset I, S.card = g+1 → ∀ j (t : ↥S → A),
      (∃ x : X, ∀ i, vanish j (t i) x) → t ∈ loci S j)
    (havoid : f ∉ (powersetCard (g+1) (univ : Finset I)).biUnion
        (fun S => incidenceSamples S (productLoci (loci S)))) :
    ∀ j, ∀ S ∈ powersetCard (g+1) (univ : Finset I),
      ¬ ∃ x : X, ∀ i ∈ S, vanish j (f i j) x := by
  intro j
  apply selected_empty_intersection g (fun i => f i j) (fun S => loci S j)
    (vanish j) (fun S hs => himage S hs j)
  intro h
  obtain ⟨S,hs,hm⟩ := mem_biUnion.mp h
  exact havoid (mem_biUnion.mpr ⟨S,hs,mem_filter.mpr ⟨mem_univ _,
    mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2⟩⟩⟩⟩)

variable [NormedField K] [AddCommGroup Y]

/-- Apply at each remaining finite place. The coefficient budgets depend
on the factor and tuple but not on the common translation. -/
theorem finiteCover (g : ℕ) (f : I → J → A) (embed : (J → A) ↪ Y)
    (loci : ∀ S : Finset I, J → Finset (↥S → A))
    (vanish : J → A → X → Prop)
    (himage : ∀ S : Finset I, S.card = g+1 → ∀ j (t : ↥S → A),
      (∃ x : X, ∀ i, vanish j (t i) x) → t ∈ loci S j)
    (havoid : f ∉ (powersetCard (g+1) (univ : Finset I)).biUnion
        (fun S => incidenceSamples S (productLoci (loci S))))
    (R : Subring K) (hR : ∀ a : R, ‖(a : K)‖ ≤ 1)
    (ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (coord : J → X → I → R) (B C : J → Finset I → ℝ)
    (hc : ∀ j, ∀ S ∈ powersetCard (g+1) (univ : Finset I), 0 ≤ B j S + C j S)
    (cert : ∀ j, ∀ S : Finset I, S.card = g+1 →
      (¬ ∃ x : X, ∀ i ∈ S, vanish j (f i j) x) →
      ∀ x : X, ∃ (T : Finset H) (label : H → I) (a p : H → K) (u : K),
        (∀ k ∈ T, label k ∈ S) ∧ ‖u‖ = 1 ∧ u = ∑ k ∈ T, a k * p k ∧
        (∀ k ∈ T, ‖a k‖ ≤ Real.exp (B j S)) ∧
        (∀ k ∈ T, ‖p k‖ ≤ Real.exp (C j S) * ‖(coord j x (label k) : K)‖))
    (base : Y → J → X) (good : Y → Prop)
    (hg : ∀ x i, ¬ good (x + embed (f i)) → ∃ j,
      hyperplaneDistance R hR ultra (coord j (base x j) i) <
        Real.exp (-(∑ S ∈ powersetCard (g+1) (univ : Finset I), (B j S + C j S)))) :
    ∀ x, (univ.filter fun i => ¬ good (x + embed (f i))).card ≤ Fintype.card J * g := by
  intro x
  let bad := fun j => univ.filter fun i =>
    hyperplaneDistance R hR ultra (coord j (base x j) i) <
      Real.exp (-(∑ S ∈ powersetCard (g+1) (univ : Finset I), (B j S + C j S)))
  have hem := product_empty_intersection g f loci vanish himage havoid
  have hb (j : J) : (bad j).card ≤ g :=
    empty_intersection_proximity g (fun i => vanish j (f i j)) (hem j) R hR ultra
      (coord j) (B j) (C j) (hc j) (cert j) (base x j)
  have sub : (univ.filter fun i => ¬ good (x + embed (f i))) ⊆ univ.biUnion bad := by
    intro i hi
    obtain ⟨j,hj⟩ := hg x i (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  simpa only [sum_const,smul_eq_mul,card_univ] using
    (sum_le_sum (s := (univ : Finset J)) (fun j _ => hb j))

end Q484.Local
