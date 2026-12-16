import Q484.Local.SelectedProduct

namespace Q484.Local
open Finset
open scoped Classical

variable {I J A R L W : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [AddCommGroup A] [Fintype A] [DecidableEq A]
  [AddCommGroup R] [Fintype R] [DecidableEq R] [Fintype W]

/-- Each receiving place and each archimedean place tests every translated
row. The remaining finite places use the geometric incidence certificate. -/
theorem placeSelection {N g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hA : Fintype.card A = N ^ (2*g)) (embed : (J → A) ↪ R)
    (loci : ∀ K : Finset I, J → Finset (↥K → A))
    (hbad : ∀ K : Finset I, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (recv : Finset L) (c q : ℕ)
    (hq : 0 < q) (hc : c ≤ Fintype.card I) (hcg : Fintype.card J * g ≤ c)
    (hi : 3 * ((Fintype.card I).choose (g+1) * (Fintype.card J * C)) < N^2)
    (hp : 3 * (Fintype.card I * Fintype.card I) < Fintype.card (J → A))
    (ht : 3 * (((recv.card + Fintype.card W) * Fintype.card R) *
      (Fintype.card I).choose c) < q^c)
    (accept : ↥recv → R → Prop) (arch : W → R → Prop)
    (good : (I → J → A) → L → R → Prop)
    (ha : ∀ v x, (univ.filter fun a : J → A => ¬ accept v (x + embed a)).card * q ≤
      Fintype.card (J → A))
    (hw : ∀ w x, (univ.filter fun a : J → A => ¬ arch w (x + embed a)).card * q ≤
      Fintype.card (J → A)) :
    let incidence := (powersetCard (g+1) (univ : Finset I)).biUnion
      (fun K => incidenceSamples K (productLoci (loci K)))
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥recv) x, accept v x → good f v.val x) →
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ recv, ∀ x,
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ Fintype.card J * g) →
    ∃ (f : I → J → A) (S : Finset R), f ∉ incidence ∧ Function.Injective f ∧
      S = univ.image (fun i => embed (f i)) ∧ S.Nonempty ∧ S.card = Fintype.card I ∧
      (∀ l x, (S.filter fun y => ¬ good f l (x+y)).card ≤ c) ∧
      (∀ w x, (S.filter fun y => ¬ arch w (x+y)).card ≤ c) := by
  intro incidence hrecv hother
  let bad := fun t : (↥recv ⊕ W) × R =>
    univ.filter fun a : J → A => ¬ Sum.elim accept arch t.1 (t.2 + embed a)
  have hb : ∀ t ∈ univ, (bad t).card ≤ Fintype.card (J → A) / q := by
    rintro ⟨v | w,x⟩ _
    · exact (Nat.le_div_iff_mul_le hq).mpr (ha v x)
    · exact (Nat.le_div_iff_mul_le hq).mpr (hw w x)
  have ht' : 3 * ((univ : Finset ((↥recv ⊕ W) × R)).card * (Fintype.card I).choose c) < q^c := by
    simpa only [card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_coe] using ht
  let allGood := fun f => Sum.elim (good f) arch
  have cover : ∀ f ∉ incidence, Function.Injective f → ∀ (l : L ⊕ W) x,
      (∃ t ∈ univ, ∀ i, ¬ allGood f l (x + embed (f i)) → f i ∈ bad t) ∨
      (univ.filter fun i => ¬ allGood f l (x + embed (f i))).card ≤ c := by
    rintro f hf hinj (l | w) x
    · by_cases hl : l ∈ recv
      · refine Or.inl ⟨(.inl ⟨l,hl⟩,x),mem_univ _,fun i h => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        exact fun h' => h (hrecv f hf hinj ⟨l,hl⟩ _ h')
      · exact Or.inr ((hother f hf hinj l hl x).trans hcg)
    · exact Or.inl ⟨(.inr w,x),mem_univ _,fun i h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨f,S,hfi,hinj,he,hS,hs,h⟩ := selectedProduct hN hg hA embed loci hbad
    univ bad c _ q hb hq hc (Nat.div_mul_le_self _ _) hi hp ht' allGood cover
  exact ⟨f,S,hfi,hinj,he,hS,hs,fun l => h (.inl l),fun w => h (.inr w)⟩

end Q484.Local
