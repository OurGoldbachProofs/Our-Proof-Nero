import Q484.Local.RegisterJet
import Q484.Local.PlaceSelection

namespace Q484.Local
open NumberField MvPolynomial Q484.Arch Q484.Tensor Finset
open scoped Classical

variable {P I F V Lab Fac Tor : Type} [Field F] [NumberField F] [AddCommGroup I]
  [Fintype I] [Fintype Lab] [DecidableEq Lab] [Nonempty Lab]
  [Fintype Fac] [DecidableEq Fac] [AddCommGroup Tor] [Fintype Tor] [DecidableEq Tor]

set_option maxHeartbeats 2200000 in
theorem registerSelection [DecidableEq I] {m₀ s₀ d J N g C : ℕ}
    (hN : 0 < N) (hg : 0 < g) (hTor : Fintype.card Tor = N ^ (2*g))
    (embed : (Fac → Tor) ↪ I)
    (loci : ∀ S : Finset Lab, Fac → Finset (↥S → Tor))
    (hbad : ∀ S : Finset Lab, S.card = g+1 → ∀ j,
      (loci S j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (recv : Finset (FinitePlace F)) (rows q : ℕ)
    (hq : 0 < q) (hc : rows ≤ Fintype.card Lab) (hcg : Fintype.card Fac * g ≤ rows)
    (hi : 3 * ((Fintype.card Lab).choose (g+1) * (Fintype.card Fac * C)) < N^2)
    (hp : 3 * (Fintype.card Lab * Fintype.card Lab) < Fintype.card (Fac → Tor))
    (hnum : 3 * (((recv.card + Fintype.card (InfinitePlace F)) * Fintype.card I) *
      (Fintype.card Lab).choose rows) < q^rows)
    (accept : ↥recv → I → Prop)
    (y : ℝ)
    (K : P → Type) [∀ v, NormedField (K v)] [∀ v, Algebra F (K v)]
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ l, k l) ≤ J)
    (π : P → Equiv.Perm (I × ↥S))
    (jet : (Fin (m₀*s₀) × Bool) → ℤ → I → (Fin d → ℕ) → MvPolynomial V F)
    (Hrow : ℝ)
    (finBound : (Lab → Fac → Tor) → FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (good : (Lab → Fac → Tor) → FinitePlace F → I → Prop) (good' : InfinitePlace F → I → Prop)
    (degree : ℕ)
    (b : ∀ v, waveDomain m₀ s₀ y → I → (Fin d → ℕ) → K v)
    (x : ∀ v, V → K v) (prec m : ℝ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain m₀ s₀ y,
      ∃ k : Fin d → ℕ, (∑ j, k j) ≤ J ∧ ∃ e, (jet u.1.1 u.1.2 i k).coeff e = z) Hrow)
    (ha : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) i, good' l i →
      ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J → ∀ e,
      ‖l.embedding ((jet u.1.1 u.1.2 i k).coeff e)‖ ≤ (2 : ℝ) ^ aa l)
    (hd : ∀ (u : waveDomain m₀ s₀ y) i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      (jet u.1.1 u.1.2 i k).totalDegree ≤ degree)
    (ht : ∀ v (u : waveDomain m₀ s₀ y) i (k : Fin d → ℕ), (∑ l, k l) ≤ J →
      ‖b v u i k - eval (x v) (MvPolynomial.map (algebraMap F (K v))
        (jet u.1.1 u.1.2 i k))‖ ≤ (2 : ℝ)^(-40 * prec))
    (ho : ∀ v u i (k : Fin d → ℕ), (∑ l, k l) ≤ J → ‖b v u i k‖ ≤ (2 : ℝ)^m) :

    let incidence := (powersetCard (g+1) (univ : Finset Lab)).biUnion
      (fun S => incidenceSamples S (productLoci (loci S)))
    (∀ v x, (univ.filter fun a : Fac → Tor => ¬ accept v (x + embed a)).card * q ≤
      Fintype.card (Fac → Tor)) →
    (∀ w x, (univ.filter fun a : Fac → Tor => ¬ good' w (x + embed a)).card * q ≤
      Fintype.card (Fac → Tor)) →
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥recv) x, accept v x → good f v.val x) →
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ recv, ∀ x,
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ Fintype.card Fac * g) →
    (∀ f ∉ incidence, Function.Injective f → ∀ (l : FinitePlace F)
      (u : waveDomain m₀ s₀ y) i, good f l i →
      ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J → ∀ e,
      l ((jet u.1.1 u.1.2 i k).coeff e) ≤ (2 : ℝ) ^ finBound f l) →
    ∃ (f : Lab → Fac → Tor) (selected : Finset I), f ∉ incidence ∧ Function.Injective f ∧
      selected = univ.image (fun i => embed (f i)) ∧ selected.card = Fintype.card Lab ∧
      RegisterJetInputs m₀ s₀ y K π (fun q z => polyGridJet S (jet q z))
        selected rows Hrow (finBound f) aa (good f) good' degree
        (fun v u => shiftedJet S (π v) 1 (b v u)) x prec m := by
  intro incidence hrec harch haccept hother hf
  obtain ⟨f,selected,havoid,hinj,he,hsel,hcard,hl,hw⟩ :=
    placeSelection hN hg hTor embed loci hbad recv rows q hq hc hcg hi hp hnum accept good'
      good hrec harch haccept hother
  exact ⟨f,selected,havoid,hinj,he,hcard,
    registerJet y K S hj π jet selected rows Hrow (finBound f) aa (good f) good' degree
      b x prec m hsel hl hw hrow (hf f havoid hinj) ha hd ht ho⟩

end Q484.Local
