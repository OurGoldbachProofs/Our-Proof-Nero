import Q484.Height.PrimeTests
import Q484.Height.MarkStability
import Q484.Stopping.Threshold

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping Finset Filter
open scoped Classical
variable {I J : Type} [Finite I] [Finite J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem prime_stability (fst snd : J → I) (e n : ℤ) (hn : n ≠ 0)
    (k : ℕ) (w : Col I J → ℂ) (H : ℕ → ℕ → ℤ) (ε : ℕ → ℕ → ℝ)
    (j l : ℕ → ℕ) (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (hH : ∀ᶠ t in atTop, ∀ i < j t, H t i ≤ (2:ℤ)^(l t))
    (hp : ∀ᶠ t in atTop, (pool t).Nonempty)
    (many : ∀ q : ℕ, ∀ᶠ t in atTop,
      2*(q + l t * (Fintype.card (MarkWord I J k)+1)) ≤ (pool t).card)
    {G : ℕ → Type} [∀ t, Group (G t)] [∀ t, Fintype (G t)]
    (r u : ℕ → ℕ) (b x D : ℕ → ℝ) (c a A₀ : ℝ)
    (hc : 0 < c) (ha : 0 < a) (hD : Tendsto D atTop atTop)
    (budget : ∀ᶠ t in atTop, 8 * (r t * u t) ≤ (pool t).card ∧
      (∀ p ∈ pool t, b t ≤ 1 / (p:ℝ)) ∧ 0 ≤ x t ∧ x t ≤ 1 ∧
      x t ≤ u t * b t ∧ c * D t ^ (-a / 2) ≤ (x t / 2) ^ (r t)) :
    let F := fun t => stageForms (symmetryForms (Col I J) k) (pureCoordinates k w)
      (H t) (ε t) (j t)
    let W := fun t (p : ↥(pool t)) => reducedEquationLattice p.val (F t)
    ∀ (B : ∀ t, ∀ p : ↥(pool t), Submodule (ZMod p.val) (MarkWord I J k → ZMod p.val))
      [∀ t, ∀ p : ↥(pool t), Fintype (B t p →ₗ[ZMod p.val] W t p)]
      (h : ∀ t, ∀ p : ↥(pool t), IsCompl (W t p) (B t p))
      (ρ : ∀ t, ∀ p : ↥(pool t), G t →*
        ((MarkWord I J k → ZMod p.val) ≃ₗ[ZMod p.val] (MarkWord I J k → ZMod p.val))),
      (∀ (v : MarkIndex I J → ℤ) (A : Matrix (MarkWord I J k) (MarkWord I J k) ℤ),
        (∀ y, (A.map (Int.castRingHom ℂ)).mulVec y =
          (n:ℂ)^k • tensorAction k (markMatrix fst snd (e:ℂ) (n:ℂ)
            (fun i => ((v (.inl (i,0)) : ℂ), (v (.inl (i,1)) : ℂ)))
            (fun i => (v (.inr i) : ℂ))) y) →
        ∀ᶠ t in atTop, ∀ p : ↥(pool t), ∃ (g : G t) (s : ZMod p.val),
          ∀ y : MarkWord I J k → ZMod p.val,
            (A.map (Int.castRingHom (ZMod p.val))).mulVec y = s • ρ t p g y) →
      (∀ᶠ t in atTop, ∀ z : ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] W t p,
        ((univ.filter (fun g : G t => complementEvent (W t) (B t) (h t) (ρ t) (r t) g z)).card : ℝ) /
          (univ : Finset (G t)).card ≤ A₀ * D t ^ (-a)) →
      ∀ᶠ t in atTop, ∀ y z, ∀ v ∈ equationSpace ℂ (F t),
        tensorAction k (markMatrix fst snd (e:ℂ) (n:ℂ) y z) v ∈ equationSpace ℂ (F t) := by
  intro F W B _ h ρ hρ upper
  let C := fun t => ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] W t p
  let E := fun t => complementEvent (W t) (B t) (h t) (ρ t) (r t)
  let s := fun t => (univ : Finset (G t))
  let z := fun t => (univ : Finset (C t))
  have hu := moving_ceil_upper s z E D hD (A := A₀) hc ha
    (Eventually.of_forall (fun t => univ_nonempty)) (by
      filter_upwards [upper] with t ht
      exact ⟨univ_nonempty, fun y _ => ht y⟩)
  refine mark_stable_of_counts fst snd (e:ℂ) (n:ℂ) k atTop
    (fun t => equationSpace ℂ (F t)) s z (fun t => successThreshold c a (D t) (z t).card)
    E (fun t => movesAt (W t) (ρ t)) ?_ hu
  intro v
  obtain ⟨A,q,he,hcount⟩ := marked_prime_tests fst snd e n hn k v
  filter_upwards [hH,hp,many q,hρ v A he,budget] with t hb hpool hs hact hbud
  intro hm
  obtain ⟨hsz,hlo,h0,h1,hx,hbudget⟩ := hbud
  have ht := hcount w (H t) (ε t) (j t) (l t) hb hm (pool t) hs hpool
    (B t) (h t) (ρ t) hact hsz hlo h0 h1 hx hbudget
  simpa only [s,z,C,E,card_univ] using ht

end Q484.Height
