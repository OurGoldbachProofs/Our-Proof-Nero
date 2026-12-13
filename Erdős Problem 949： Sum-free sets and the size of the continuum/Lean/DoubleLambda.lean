import LargeDeltaCard
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Cohen Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

private theorem combine {κ a b : M}
    (ha : IsInfCardinalM a) (hb : IsCardinalM b) (la : a ∈ₘ κ) (lb : b ∈ₘ κ) :
    IsInfCardinalM (a ∪ₘ b) ∧ (a ∪ₘ b) ∈ₘ κ ∧ a ⊆ₘ (a ∪ₘ b) ∧ b ⊆ₘ (a ∪ₘ b) := by
  have sa : a ⊆ₘ (a ∪ₘ b) := fun _ h => mem_unionM.mpr (Or.inl h)
  have sb : b ⊆ₘ (a ∪ₘ b) := fun _ h => mem_unionM.mpr (Or.inr h)
  have e : (a ∪ₘ b) = a ∨ (a ∪ₘ b) = b := by
    rcases ord_trichotomy ha.1.1 hb.1 with h|h|h
    · exact Or.inr (extM fun z => ⟨fun hz => (mem_unionM.mp hz).elim (hb.1.1 _ h z) id,sb z⟩)
    · subst b
      exact Or.inl (extM fun z => ⟨fun hz => (mem_unionM.mp hz).elim id id,sa z⟩)
    · exact Or.inl (extM fun z => ⟨fun hz => (mem_unionM.mp hz).elim id (ha.1.1.1 _ h z),sa z⟩)
  refine ⟨⟨?_,subM_trans ha.2 sa⟩,?_,sa,sb⟩
  · rcases e with h|h
    · rw [h]; exact ha.1
    · rw [h]; exact hb
  · rcases e with h|h
    · rwa [h]
    · rwa [h]

private theorem larger {μ X : M} (hμ : IsInfCardinalM μ) (sub : cardM X ⊆ₘ μ) :
    ¬ CardLeM (succCardM μ) X := by
  intro h
  have hs := succCardM_spec hμ.1
  apply not_cardLeM_of_ord_lt hs.1 hs.2.2.1
  exact cardLeM_trans h (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq X)))
    (cardLeM_of_subM sub))

/-- The successor of the maximum of ω₁, the cardinal of the supplied
ordinal and the size of the low coordinates satisfies every bound. -/
theorem lambdas {κ : M} (hc : IsCardinalM κ) (unc : omegaM M ∈ₘ κ)
    (lim : ∀ μ, μ ∈ₘ κ → IsInfCardinalM μ → succCardM μ ∈ₘ κ)
    {b low : M → M} (hb : DefFn1 M b) (hl : DefFn1 M low)
    (below : ∀ i, i ∈ₘ succCardM (omegaM M) → b i ∈ₘ κ)
    (small : ∀ i, i ∈ₘ succCardM (omegaM M) → ¬ CardLeM κ (low i)) :
    ∃ size : M → M, DefFn1 M size ∧ ∀ i, i ∈ₘ succCardM (omegaM M) →
      IsRegularCardM (size i) ∧ succCardM (omegaM M) ∈ₘ size i ∧ b i ∈ₘ size i ∧
      size i ∈ₘ κ ∧ ¬ CardLeM (size i) (low i) := by
  let base := fun i => (succCardM (omegaM M) ∪ₘ cardM (b i)) ∪ₘ cardM (low i)
  have df : DefFn1 M base := DefFn1.comp2
    ((hb.comp defFn1_cardM).comp (DefFn2.fix_left defFn2_unionM (succCardM (omegaM M))))
    (hl.comp defFn1_cardM) defFn2_unionM
  refine ⟨fun i => succCardM (base i),df.comp defFn1_succCardM,?_⟩
  intro i hi
  have inf : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  have cs := succCardM_isRegular inf
  have bo := isOrdinalM_mem hc.1 (below i hi)
  have bsmall := (LargeDelta.small_iff hc (b i)).mp (not_cardLeM_of_ord_lt hc (below i hi))
  obtain ⟨cin,cinlt,sub₁,sub₂⟩ := combine cs.1 (cardM_isCardinal (b i))
    (lim _ unc inf) bsmall
  obtain ⟨big,biglt,sub₃,sub₄⟩ := combine cin (cardM_isCardinal (low i)) cinlt
    ((LargeDelta.small_iff hc _).mp (small i hi))
  have spec := succCardM_spec big.1
  have rank : ∀ a : M, IsOrdinalM a → ¬ CardLeM (succCardM (base i)) a →
      a ∈ₘ succCardM (base i) := by
    intro a ho ne
    rcases ord_trichotomy ho spec.1.1 with h|h|h
    · exact h
    · exact (ne (by rw [h]; exact cardLeM_refl _)).elim
    · exact (ne (cardLeM_of_subM (ho.1 _ h))).elim
  refine ⟨succCardM_isRegular big,rank _ cs.1.1.1 ?_,rank _ bo ?_,lim _ biglt big,
    larger big sub₄⟩
  · apply larger big
    rw [cardM_eq_self cs.1.1]
    exact subM_trans sub₁ sub₃
  · exact larger big (subM_trans sub₂ sub₃)

theorem extract {κ A μ : M} (hc : IsCardinalM κ) (large : CardLeM κ A)
    (lt : μ ∈ₘ κ) : ∃ J, J ⊆ₘ A ∧ CardEqM J μ := by
  obtain ⟨f,hf,inj⟩ := cardLeM_trans (cardLeM_of_subM (hc.1.1 μ lt)) large
  have defn := DefFn2.fix_left defFn2_appM f
  let J := imageM μ defn
  have sub : J ⊆ₘ A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (mem_imageM defn).mp hy
    exact appM_mem hf hx
  refine ⟨J,sub,cardLeM_antisymm (Constructible.cardLeM_imageM μ defn) ?_⟩
  have maps : ∀ x, x ∈ₘ μ → (f ⬝ₘ x) ∈ₘ J := fun x hx => (mem_imageM defn).mpr ⟨x,hx,rfl⟩
  refine ⟨mkFuncM μ defn,isFuncM_mkFuncM defn maps,?_⟩
  intro x hx y hy eq
  rw [appM_mkFuncM defn maps hx,appM_mkFuncM defn maps hy] at eq
  exact inj x hx y hy eq

#print axioms lambdas
#print axioms extract
end E949.Double
