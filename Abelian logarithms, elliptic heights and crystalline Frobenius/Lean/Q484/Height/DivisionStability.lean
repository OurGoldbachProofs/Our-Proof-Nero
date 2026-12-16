import Q484.Height.MarkTestCount
import Q484.Height.MarkStability

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping Finset Filter
open scoped Classical
variable {I J : Type} [Finite I] [Finite J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem mark_stable_by_division (fst snd : J → I) (e n : ℤ) (hn : n ≠ 0)
    (k : ℕ) (w : Col I J → ℂ) (H : ℕ → ℕ → ℤ) (ε : ℕ → ℕ → ℝ)
    (j r : ℕ → ℕ) (pool : ℕ → Finset ℕ)
    (hH : ∀ᶠ l in atTop, ∀ i < j l, H l i ≤ (2:ℤ)^(r l))
    (hp : ∀ᶠ l in atTop, (pool l).Nonempty ∧ ∀ p ∈ pool l, p.Prime)
    (size : ∀ q : ℕ, ∀ᶠ l in atTop,
      2*(q + r l * (Fintype.card (MarkWord I J k)+1)) ≤ (pool l).card)
    {G C : ℕ → Type} [∀ l, Group (G l)] [∀ l, Fintype (G l)]
    {X : ℕ → ℕ → Type} [∀ l p, MulAction (G l) (X l p)]
    (W : ∀ l p, X l p) (space : ∀ l p, X l p → Submodule (ZMod p) (MarkWord I J k → ZMod p))
    (u : ∀ l, Finset (C l)) (m : ℕ → ℕ) (E : ∀ l, G l → C l → Prop) :
    let F := fun l => stageForms (symmetryForms (Col I J) k) (pureCoordinates k w)
      (H l) (ε l) (j l)
    (∀ᶠ l in atTop, ∀ p ∈ pool l, space l p (W l p) = reducedEquationLattice p (F l)) →
    (∀ (b : MarkIndex I J → ℤ) (A : Matrix (MarkWord I J k) (MarkWord I J k) ℤ),
      (∀ x, (A.map (Int.castRingHom ℂ)).mulVec x =
        (n:ℂ)^k • tensorAction k (markMatrix fst snd (e:ℂ) (n:ℂ)
          (fun i => ((b (.inl (i,0)) : ℂ), (b (.inl (i,1)) : ℂ)))
          (fun t => (b (.inr t) : ℂ))) x) →
      ∀ᶠ l in atTop, ∀ p ∈ pool l, ∃ g : G l, ∀ x ∈ reducedEquationLattice p (F l),
        (A.map (Int.castRingHom (ZMod p))).mulVec x ∈ space l p (g • W l p)) →
    (∀ᶠ l in atTop, ∀ g : G l,
      (pool l).card ≤ 8 * ((pool l).filter (fun p => ¬ g • W l p = W l p)).card →
      m l ≤ ((u l).filter (E l g)).card) →
    (∀ᶠ l in atTop, (u l).Nonempty ∧ ∀ c ∈ u l,
      3 * ((u l).card * (univ.filter (fun g => E l g c)).card) <
        (univ : Finset (G l)).card * m l) →
    ∀ᶠ l in atTop, ∀ y z, ∀ x ∈ equationSpace ℂ (F l),
      tensorAction k (markMatrix fst snd (e:ℂ) (n:ℂ) y z) x ∈ equationSpace ℂ (F l) := by
  intro F hW hact hcomplement upper
  refine mark_stable_of_counts fst snd (e:ℂ) (n:ℂ) k atTop
    (fun l => equationSpace ℂ (F l)) (fun l => (univ : Finset (G l))) u m E
    (fun l g (p : ℕ) => ¬ g • W l p = W l p) ?_ upper
  intro b
  obtain ⟨A,q,he,hcount⟩ := marked_test_count fst snd e n hn k b
  filter_upwards [hH,hp,size q,hW,hact b A he,hcomplement] with l hb hprime hs hw ha hcomp
  intro hm
  obtain ⟨t,ht,hsub,hcard,hhalf⟩ := hcount w (H l) (ε l) (j l) (r l) hb
    (pool l) hprime.2 hs hprime.1 (W l) (space l) hw ha hm
  refine ⟨t,ht,?_,?_⟩
  · intro p hpt
    refine (hhalf p hpt).trans (Nat.mul_le_mul_left 2 (card_le_card ?_))
    intro g hg
    simpa only [Finset.mem_filter] using hg
  · intro g _ hg
    apply hcomp g
    refine hcard.trans ((Nat.mul_le_mul_left 2 hg).trans ?_)
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_left 8
    apply card_le_card
    intro p hpt
    simp only [Finset.mem_filter] at hpt ⊢
    exact ⟨hsub hpt.1,hpt.2⟩

end Q484.Height
