import Q484.Local.IncidenceProduct
import Q484.Local.TranslateTests

namespace Q484.Local
open Finset
open scoped Classical

variable {I J A R L T : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [AddCommGroup A] [Fintype A] [DecidableEq A]
  [AddCommGroup R] [DecidableEq R] [DecidableEq T]

/-- Randomness is confined to the torsion subgroup. The tests can range
over every row of the larger marked grid, including all division labels. -/
theorem selectedProduct {N g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hA : Fintype.card A = N ^ (2*g)) (embed : (J → A) ↪ R)
    (loci : ∀ K : Finset I, J → Finset (↥K → A))
    (hbad : ∀ K : Finset I, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (tests : Finset T) (bad : T → Finset (J → A)) (c b q : ℕ)
    (hb : ∀ t ∈ tests, (bad t).card ≤ b)
    (hq : 0 < q) (hc : c ≤ Fintype.card I) (hbq : b * q ≤ Fintype.card (J → A))
    (hi : 3 * ((Fintype.card I).choose (g+1) * (Fintype.card J * C)) < N^2)
    (hp : 3 * (Fintype.card I * Fintype.card I) < Fintype.card (J → A))
    (ht : 3 * (tests.card * (Fintype.card I).choose c) < q^c)
    (good : (I → J → A) → L → R → Prop) :
    let incidence := (powersetCard (g+1) (univ : Finset I)).biUnion
      (fun K => incidenceSamples K (productLoci (loci K)))
    (∀ f ∉ incidence, Function.Injective f → ∀ l x,
      (∃ t ∈ tests, ∀ i, ¬ good f l (x + embed (f i)) → f i ∈ bad t) ∨
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ c) →
    ∃ (f : I → J → A) (S : Finset R), f ∉ incidence ∧ Function.Injective f ∧
      S = univ.image (fun i => embed (f i)) ∧ S.Nonempty ∧ S.card = Fintype.card I ∧
      ∀ l x, (S.filter fun y => ¬ good f l (x+y)).card ≤ c := by
  intro incidence cover
  have hsmall := selection_growth hN hq (Fintype.card_pos (α := I)) hc
    (product_incidence_union_count hN hg hA loci hbad) hbq hi hp ht
  obtain ⟨f, havoid, hinj, htests, _⟩ :=
    select_shifts_and_partition incidence tests bad c b 1 hb hsmall
  let p := fun i => embed (f i)
  have hpinj : Function.Injective p := embed.injective.comp hinj
  refine ⟨f, univ.image p, havoid, hinj, rfl, univ_nonempty.image p,
    (card_image_of_injective _ hpinj).trans card_univ, ?_⟩
  intro l x
  let failures := univ.filter fun i => ¬ good f l (x + p i)
  have hf : failures.card ≤ c := by
    rcases cover f havoid hinj l x with ⟨t, ht', he⟩ | hs
    · refine (card_le_card ?_).trans (htests t ht').le
      intro i h
      exact mem_filter.mpr ⟨mem_univ _, he i (mem_filter.mp h).2⟩
    · exact hs
  have hcard : (failures.image p).card ≤ failures.card := card_image_le
  refine (card_le_card ?_).trans (hcard.trans hf)
  intro y hy
  obtain ⟨hm,hg'⟩ := mem_filter.mp hy
  obtain ⟨i, hi', rfl⟩ := mem_image.mp hm
  exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi',hg'⟩, rfl⟩

end Q484.Local
