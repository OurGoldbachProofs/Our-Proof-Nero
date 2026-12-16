import Q484.Main.SimultaneousPlaces
import Q484.Local.OtherShiftData

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Main
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open Q484.Scales

open Q484.Projection.ProjectiveChart Q484.PositiveSection

open Q484.Projection Q484.AddSection Q484.AddGraph Q484.AddChange

/-- On the fixed arithmetic tower the same count handles every place,
including places outside the receiving set. -/
theorem simultaneous_shifts {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [NontriviallyNormedField L] [Algebra K L] [IsAlgClosed L] [IsUltrametricDist L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (e : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}
    (p : ℕ) [Fact p.Prime] (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (rows : receivingRows E e v C.U C.coord B k m D Q label)
    (P : E.points) (params : E.parameters (Fin n)) (hc : E.goodParameters params)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    {Idx : Type} [Fintype Idx] (f : A.variety.left ⟶ space Idx K) (i : Idx)
    [IsClosedImmersion f] (hf : f ≫ projection Idx K = A.variety.hom)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hne : Nonempty (f ⁻¹ᵁ U K i))
    (hC : C.U = E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i))
    (count : powerTorsionSource K Ω) (hggk : GGKComparison (K := K) A)
    (hpos : 0 < n) (hk : 0 < k) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) (hm : Tendsto m atTop atTop)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (size : ∀ᶠ r in atTop, Module.finrank K (D r) ≤ (m r ^ k)^(n^2+n+1)) :
    ∃ c e₀ height : ℕ, Fintype.card (Option (Fin n)) * g ≤ c ∧
    ∃ (Cinc : ℕ) (H G : ℝ), 0 ≤ H ∧ 0 ≤ G ∧ ∀ᶠ r in atTop,
      let N := m r ^ k
      let s := ⌈smoothR (m r)^31⌉₊^2
      ∀ [NeZero N] [NumberField (D r)],
      N • Q r = restrictPoints E.total (fieldPointArrow K (D r)) P →
      Function.Injective (label r) →
      ∃ (q : ℕ) (accept : ↥(receivingPlaces (D r) place) → FullGrid (Fin n) N → Prop)
        (arch : InfinitePlace (D r) → FullGrid (Fin n) N → Prop),
      0 < q ∧ c ≤ s ∧ 3 * (s.choose (g+1) * (Fintype.card (Option (Fin n))*Cinc)) < N^2 ∧
      3 * (s*s) < Fintype.card (Option (Fin n) → Fin n → ZMod N) ∧
      3 * ((((receivingPlaces (D r) place).card + Fintype.card (InfinitePlace (D r))) *
        Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q^c ∧
      (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ accept w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w x, arch w x → rowHeight C (Q r) (label r) x w.embedding ≤ (N:ℝ)^height) ∧
      (∀ w x, accept w x → ∀ (hx : chartKeep C (Q r) (label r) x) j t,
        ‖algebraMap (D r) (receiveField (D r) p place ((receivingIndex (D r) place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock (Q r) (label r) x j).toMul.left (hx j))‖ ≤
            (p : ℝ)^e₀) ∧
      ∀ {T : Type} [Fintype T] [DecidableEq T],
      ∃ loci : ∀ S : Finset T, Option (Fin n) → Finset (↥S → Fin n → ZMod N),
      (∀ S : Finset T, S.card = g+1 → ∀ a,
        (loci S a).card ≤ Cinc * N ^ (2 * (g + (g+1)*(g-1)))) ∧
      ∀ f ∉ (powersetCard (g+1) (univ : Finset T)).biUnion
        (fun S => incidenceSamples S (productLoci (loci S))), Function.Injective f →
      ∃ (base : FinitePlace (D r) → ℝ) (cost : FinitePlace (D r) → Option (Fin n) → Finset T → ℝ),
        (∀ v, 0 ≤ base v) ∧ (∀ q, coefficientCost q base (fun _ => 0) ≤
          H * (1 + Real.log N)) ∧
        (∀ v j (S : Finset T), S.card = g+1 → 0 ≤ cost v j S) ∧
        (∀ j (S : Finset T), S.card = g+1 → ∀ q : Finset (FinitePlace (D r)),
          ∑ v ∈ q, cost v j S / Module.finrank ℚ (D r) ≤ G) ∧
        ∀ v ∉ receivingPlaces (D r) place, ∀ (x : FullGrid (Fin n) N) (j : Option (Fin n)) (S : Finset T),
          S.card = g+1 → ∃ i ∈ S,
          let y := x + gridTorsionEmbed (Fin n) N (f i)
          ∀ (h : chartKeep C (Q r) (label r) y) t,
            v (sectionValue C.U (C.coord t) (gridBlock (Q r) (label r) y j).toMul.left (h j)) ≤
              Real.exp (base v + cost v j S) := by
  obtain ⟨c,e₀,height,hc',grid⟩ := simultaneous_places E e v C B p hn place heq rows P params hc
    bost f i hi (by rw [hC]; exact le_rfl) hpos hk g hm size
  obtain ⟨Cinc,H,G,hH,hG,other⟩ := otherShiftData E f hf i C hC count P hne g hg hdim hggk
  refine ⟨c,e₀,height,hc',Cinc,H,G,hH,hG,?_⟩
  filter_upwards [grid Cinc] with r hr
  intro N s _ _ hQ hinj
  obtain ⟨q,accept,arch,hq,hs,hinc,hrep,ht,ha,hw,hheight,hrecv⟩ := hr hQ hinj
  refine ⟨q,accept,arch,hq,hs,hinc,hrep,ht,ha,hw,hheight,hrecv,?_⟩
  intro T _ _
  exact other (P := T) (D r).val (Q r) (label r) hinj hQ (receivingPlaces (D r) place)

end Q484.Main
