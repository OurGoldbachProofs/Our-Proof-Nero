import Q484.Local.UniformChartBound
import Q484.Local.SelectedGrid
open Q484.Projection.ProjectiveChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Finset

variable {K : Type} [Field K] {P : Type} (A : AbelianVariety K) (emb : A.variety.left ⟶ space P K) (coord : P)

theorem mem_outsideTuples {Lab Tor : Type} [Fintype Tor] [DecidableEq Tor]
    (label : Tor → (fieldSource K ⟶ A.variety)) (S : Finset Lab) (t : ↥S → Tor)
    (h : ∃ x : fieldSource K ⟶ A.variety, ∀ i,
      pointSupport A.variety (label (t i) * x) ∉ emb ⁻¹ᵁ U K coord) :
    t ∈ outsideTuples A emb coord label S :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

variable {I J Tor R L W T H : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [AddCommGroup Tor] [Fintype Tor] [DecidableEq Tor]
  [AddCommGroup R] [DecidableEq R] [DecidableEq T] [Fintype H] [DecidableEq H]

/-- Select one family simultaneously for the finite and infinite places.
At the untested finite places the empty intersection certificate applies. -/
theorem projectiveGrid {N g C : ℕ} (label : J → Tor → (fieldSource K ⟶ A.variety)) (hN : 0 < N) (hg : 0 < g)
    (hA : Fintype.card Tor = N ^ (2*g)) (embed : (J → Tor) ↪ R)
    (bound : ∀ S : Finset I, S.card = g+1 → ∀ a,
      (outsideTuples A emb coord (label a) S).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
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
        ¬ ∃ x : fieldSource K ⟶ A.variety, ∀ i ∈ S,
          pointSupport A.variety (label a (f i a) * x) ∉ emb ⁻¹ᵁ U K coord
    (∀ f, empty f → Function.Injective f → ∀ l x,
      (∃ t ∈ tests, ∀ i, ¬ good f l (x + embed (f i)) → ∃ j h, f i j ∈ s t j h) ∨
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ Fintype.card J * g) →
    (∀ w x, ∃ t ∈ tests, ∀ a : J → Tor, ¬ arch w (x + embed a) → ∃ j h, a j ∈ s t j h) →
    ∃ (f : I → J → Tor) (S : Finset R), empty f ∧ Function.Injective f ∧
      S = univ.image (fun i => embed (f i)) ∧ S.Nonempty ∧ S.card = Fintype.card I ∧
      (∀ l x, (S.filter fun y => ¬ good f l (x+y)).card ≤ c) ∧
      (∀ w x, (S.filter fun y => ¬ arch w (x+y)).card ≤ c) := by
  intro empty hf ha
  let loci := fun S : Finset I => fun a : J => outsideTuples A emb coord (label a) S
  have hemt (f : I → J → Tor) (ha' : f ∉ (powersetCard (g+1) (univ : Finset I)).biUnion
      (fun S => incidenceSamples S (productLoci (loci S)))) : empty f :=
    product_empty_intersection g f loci
      (fun a t x => pointSupport A.variety (label a t * x) ∉ emb ⁻¹ᵁ U K coord)
      (fun S _ a t h => mem_outsideTuples A emb coord (label a) S t h) ha'
  obtain ⟨f,S,hfi,hinj,he,hS,hs,h₁,h₂⟩ :=
    selectedGrid hN hg hA embed loci bound tests s c b q count scale hq hc hcg
      hi hp ht good arch (fun f h => hf f (hemt f h)) ha
  exact ⟨f,S,hemt f hfi,hinj,he,hS,hs,h₁,h₂⟩

end Q484.Local
