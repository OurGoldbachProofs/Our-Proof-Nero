import Q484.Local.PlaceSelection
import Q484.Local.TranslateTests

namespace Q484.Local
open Finset
open scoped Classical

variable {I J A R L W : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [AddCommGroup A] [Fintype A] [DecidableEq A]
  [AddCommGroup R] [Fintype R] [DecidableEq R] [Fintype W]

/-- Each receiving place and each archimedean place tests every translated
row. The remaining finite places use the geometric incidence certificate. -/
theorem synchronousSample {N g C : ℕ} (hN : 0 < N) (hg : 0 < g)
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
      (∀ l x, (S.filter fun y => x+y ∈ (univ.filter fun i => ¬ good f l i)).card ≤ c) ∧
      (∀ w x, (S.filter fun y => x+y ∈ (univ.filter fun i => ¬ arch w i)).card ≤ c) := by
  intro incidence hrecv hother
  obtain ⟨f, S, hfi, hinj, he, hS, hs, hf, harch⟩ :=
    placeSelection hN hg hA embed loci hbad recv c q hq hc hcg hi hp ht
      accept arch good ha hw hrecv hother
  refine ⟨f, S, hfi, hinj, he, hS, hs, ?_, ?_⟩
  · intro l x
    simpa only [mem_filter, mem_univ, true_and] using hf l x
  · intro w x
    simpa only [mem_filter, mem_univ, true_and] using harch w x

theorem finiteSynchronousSample [DecidableEq L] (p c b : ℕ) (hp : 0 < p)
    (support : Finset L) (bad : L → Finset R) (bad' : W → Finset R)
    (hs : ∀ l ∉ support, bad l = ∅)
    (hf : ∀ l ∈ support, (bad l).card ≤ b) (ha : ∀ w, (bad' w).card ≤ b)
    (small : (p^2 * p^2) * Fintype.card R ^ (p^2 - 1) +
      ((support.card + Fintype.card W) * Fintype.card R) *
        ((p^2).choose c * (b^c * Fintype.card R ^ (p^2 - c))) <
      Fintype.card R ^ (p^2)) :
    ∃ S : Finset R, S.Nonempty ∧ S.card = p^2 ∧
      (∀ l x, (S.filter fun y => x + y ∈ bad l).card ≤ c) ∧
      (∀ w x, (S.filter fun y => x + y ∈ bad' w).card ≤ c) := by
  letI : NeZero (p^2) := ⟨by positivity⟩
  let test := fun t : (↥support ⊕ W) × R =>
    (Sum.elim (fun l : ↥support => bad l.val) bad' t.1).map
      (Equiv.addLeft t.2).symm.toEmbedding
  have hb : ∀ t ∈ univ, (test t).card ≤ b := by
    rintro ⟨l | w, x⟩ _
    · simpa [test] using hf l.val l.property
    · simpa [test] using ha w
  let good := fun (_ : Fin (p^2) → R) (l : L ⊕ W) (y : R) =>
    y ∉ Sum.elim bad bad' l
  have hit (t : ↥support ⊕ W) (x y : R)
      (h : x + y ∈ Sum.elim (fun l : ↥support => bad l.val) bad' t) :
      y ∈ test (t,x) :=
    mem_map.mpr ⟨x+y, h, (Equiv.addLeft x).symm_apply_apply y⟩
  obtain ⟨f,S,_,_,_,hS,hcard,h⟩ :=
    selectTranslateTests (J := Fin (p^2)) (L := L ⊕ W) ∅ univ test c b hb
      (by simpa [Fintype.card_prod, Fintype.card_sum] using small) good (by
        intro f _ _
        rintro (l | w) x
        · by_cases hl : l ∈ support
          · exact Or.inl ⟨(.inl ⟨l,hl⟩,x), mem_univ _,
              fun j hj => hit (.inl ⟨l,hl⟩) x (f j) (not_not.mp hj)⟩
          · exact Or.inr (by simp [good, hs l hl])
        · exact Or.inl ⟨(.inr w,x), mem_univ _,
            fun j hj => hit (.inr w) x (f j) (not_not.mp hj)⟩)
  refine ⟨S, hS, by simpa using hcard, ?_, ?_⟩
  · intro l x
    simpa [good] using h (.inl l) x
  · intro w x
    simpa [good] using h (.inr w) x

theorem synchronousSampleSize (r : ℝ) (hr : 1 ≤ r) (S : Finset R)
    (hs : S.card = ⌈r^31⌉₊^2) :
    r^31 ≤ (⌈r^31⌉₊ : ℝ) ∧ (S.card : ℝ) ≤ 4*r^62 := by
  have h : 1 ≤ r^31 := one_le_pow₀ hr
  have hceil : (⌈r^31⌉₊ : ℝ) ≤ 2*r^31 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ r^31 by linarith)]
  refine ⟨Nat.le_ceil _, ?_⟩
  calc
    (S.card : ℝ) = (⌈r^31⌉₊ : ℝ)^2 := by rw [hs, Nat.cast_pow]
    _ ≤ (2*r^31)^2 := by gcongr
    _ = 4*r^62 := by ring

end Q484.Local
