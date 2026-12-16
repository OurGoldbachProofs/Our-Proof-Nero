import Q484.Local.ProductTests
import Q484.Local.FiniteCover

namespace Q484.Local
open Finset
open scoped Classical

variable {I J A R L W T H : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [AddCommGroup A] [Fintype A] [DecidableEq A]
  [AddCommGroup R] [DecidableEq R] [DecidableEq T] [Fintype H] [DecidableEq H]

/-- Select one family simultaneously for the finite and infinite places.
At the untested finite places the empty intersection certificate applies. -/
theorem selectedGrid {N g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hA : Fintype.card A = N ^ (2*g)) (embed : (J → A) ↪ R)
    (loci : ∀ K : Finset I, J → Finset (↥K → A))
    (hbad : ∀ K : Finset I, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (tests : Finset T) (s : T → J → H → Finset A) (c b q : ℕ)
    (count : ∀ t ∈ tests, ∀ j h, (s t j h).card ≤ b)
    (scale : Fintype.card J * Fintype.card H * b * q ≤ Fintype.card A)
    (hq : 0 < q) (hc : c ≤ Fintype.card I) (hcg : Fintype.card J * g ≤ c)
    (hi : 3 * ((Fintype.card I).choose (g+1) * (Fintype.card J * C)) < N^2)
    (hp : 3 * (Fintype.card I * Fintype.card I) < Fintype.card (J → A))
    (ht : 3 * (tests.card * (Fintype.card I).choose c) < q^c)
    (good : (I → J → A) → L → R → Prop) (arch : W → R → Prop) :
    let incidence := (powersetCard (g+1) (univ : Finset I)).biUnion
      (fun K => incidenceSamples K (productLoci (loci K)))
    (∀ f ∉ incidence, Function.Injective f → ∀ l x,
      (∃ t ∈ tests, ∀ i, ¬ good f l (x + embed (f i)) → ∃ j h, f i j ∈ s t j h) ∨
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ Fintype.card J * g) →
    (∀ w x, ∃ t ∈ tests, ∀ a : J → A, ¬ arch w (x + embed a) → ∃ j h, a j ∈ s t j h) →
    ∃ (f : I → J → A) (S : Finset R), f ∉ incidence ∧ Function.Injective f ∧
      S = univ.image (fun i => embed (f i)) ∧ S.Nonempty ∧ S.card = Fintype.card I ∧
      (∀ l x, (S.filter fun y => ¬ good f l (x+y)).card ≤ c) ∧
      (∀ w x, (S.filter fun y => ¬ arch w (x+y)).card ≤ c) := by
  intro incidence hf ha
  let bad := fun t => univ.filter fun a : J → A => ∃ j h, a j ∈ s t j h
  obtain ⟨B, hb, hbq⟩ := product_tests_count tests bad s b q
    (fun _ _ _ hm => (mem_filter.mp hm).2) count scale
  let allGood := fun f => Sum.elim (good f) arch
  have cover : ∀ f ∉ incidence, Function.Injective f → ∀ (l : L ⊕ W) x,
      (∃ t ∈ tests, ∀ i, ¬ allGood f l (x + embed (f i)) → f i ∈ bad t) ∨
      (univ.filter fun i => ¬ allGood f l (x + embed (f i))).card ≤ c := by
    rintro f hfi hinj (l | w) x
    · rcases hf f hfi hinj l x with ⟨t,hm,hw⟩ | h
      · exact Or.inl ⟨t,hm,fun i h => mem_filter.mpr ⟨mem_univ _,hw i h⟩⟩
      · exact Or.inr (h.trans hcg)
    · obtain ⟨t,hm,hw⟩ := ha w x
      exact Or.inl ⟨t,hm,fun i h => mem_filter.mpr ⟨mem_univ _,hw (f i) h⟩⟩
  obtain ⟨f,S,hfi,hinj,he,hS,hs,h⟩ :=
    selectedProduct hN hg hA embed loci hbad tests bad c B q hb hq hc hbq hi hp ht allGood cover
  exact ⟨f,S,hfi,hinj,he,hS,hs,fun l => h (.inl l),fun w => h (.inr w)⟩

end Q484.Local
