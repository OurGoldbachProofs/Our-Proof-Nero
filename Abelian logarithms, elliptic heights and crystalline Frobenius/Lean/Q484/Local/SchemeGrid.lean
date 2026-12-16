import Q484.Local.FixedIntersection
import Q484.Local.SelectedGrid

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Finset

variable {K : Type} [Field K] {A E : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
variable {I J Tor R L W T H : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [AddCommGroup Tor] [Fintype Tor] [DecidableEq Tor]
  [AddCommGroup R] [DecidableEq R] [DecidableEq T] [Fintype H] [DecidableEq H]

/-- Select one family simultaneously for the finite and infinite places.
At the untested finite places the empty intersection certificate applies. -/
theorem schemeGrid {N g C : ℕ} (j : E ⟶ A) (label : J → Tor → (fieldSource K ⟶ A)) (hN : 0 < N) (hg : 0 < g)
    (hA : Fintype.card Tor = N ^ (2*g)) (embed : (J → Tor) ↪ R)
    (inj : ∀ a, Function.Injective (label a))
    (torsion : ∀ a t, label a t ^ N = 1)
    (points : Finset (Fin (g+1) → (fieldSource K ⟶ A)))
    (includePoints : ∀ u : Fin (g+1) → (fieldSource K ⟶ A), (∀ i, u i ^ N = 1) →
      pointSupport (incidencePower (Fin (g+1)) A) (Pi.lift u) ∈
        closure (Set.range (incidenceMap (Fin (g+1)) j).left) → u ∈ points)
    (bound : points.card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (tests : Finset T) (s : T → J → H → Finset Tor) (c b q : ℕ)
    (count : ∀ t ∈ tests, ∀ j h, (s t j h).card ≤ b)
    (scale : Fintype.card J * Fintype.card H * b * q ≤ Fintype.card Tor)
    (hq : 0 < q) (hc : c ≤ Fintype.card I) (hcg : Fintype.card J * g ≤ c)
    (hi : 3 * ((Fintype.card I).choose (g+1) * (Fintype.card J * C)) < N^2)
    (hp : 3 * (Fintype.card I * Fintype.card I) < Fintype.card (J → Tor))
    (ht : 3 * (tests.card * (Fintype.card I).choose c) < q^c)
    (good : (I → J → Tor) → L → R → Prop) (arch : W → R → Prop) :
    let empty := fun f : I → J → Tor =>
      ∀ a, ∀ S ∈ powersetCard (g+1) (univ : Finset I),
        ¬ ∃ x : fieldSource K ⟶ A, ∀ i ∈ S, ∃ y : fieldSource K ⟶ E,
          y ≫ j = label a (f i a) * x
    (∀ f, empty f → Function.Injective f → ∀ l x,
      (∃ t ∈ tests, ∀ i, ¬ good f l (x + embed (f i)) → ∃ j h, f i j ∈ s t j h) ∨
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ Fintype.card J * g) →
    (∀ w x, ∃ t ∈ tests, ∀ a : J → Tor, ¬ arch w (x + embed a) → ∃ j h, a j ∈ s t j h) →
    ∃ (f : I → J → Tor) (S : Finset R), empty f ∧ Function.Injective f ∧
      S = univ.image (fun i => embed (f i)) ∧ S.Nonempty ∧ S.card = Fintype.card I ∧
      (∀ l x, (S.filter fun y => ¬ good f l (x+y)).card ≤ c) ∧
      (∀ w x, (S.filter fun y => ¬ arch w (x+y)).card ≤ c) := by
  intro empty hf ha
  have hb := fixedIntersection (Lab := I) j label g inj torsion points includePoints bound
  obtain ⟨f,S,hfi,hinj,he,hS,hs,h₁,h₂⟩ :=
    selectedGrid hN hg hA embed (schemeLoci j label g) hb tests s c b q count scale hq hc hcg
      hi hp ht good arch (fun f h => hf f (schemeLoci_empty j label g f h)) ha
  exact ⟨f,S,schemeLoci_empty j label g f hfi,hinj,he,hS,hs,h₁,h₂⟩

end Q484.Local
