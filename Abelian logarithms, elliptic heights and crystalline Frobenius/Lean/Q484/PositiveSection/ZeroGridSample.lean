import Q484.PositiveSection.ZeroGridEval
import Q484.PositiveSection.ZeroArchSelection
import Q484.Local.OtherAcceptance

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.PositiveSection
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

theorem zeroGridSample {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal] (p : ℕ) [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {g s c e₀ height Cinc : ℕ} {H₀ G : ℝ}
    (sel : gridSelection (E := E) C Q label place p g s c e₀ height Cinc H₀ G)
    {T : Type} [Fintype T] [DecidableEq T] {I : Type*}
    (P : I → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
    (d : ℕ) (H B : ℝ) (hd : ∀ j, (P j).totalDegree ≤ d)
    (hc : jointEnvelope (K := F) (fun z => ∃ j a, (P j).coeff a = z) H)
    (budget : H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
      ((Fintype.card T).choose (g+1) : ℝ) * G ≤ B - Real.log N)
    (family : FullGrid (Fin n) N → F → Prop)
    (he : ∀ x z, family x z → z = 0 ∨
      ∃ j, MvPolynomial.eval (zeroTupleCoord C label x) (P j) = z) :
      ∃ (q : ℕ) (accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop)
        (arch : InfinitePlace F → FullGrid (Fin n) N → Prop)
        (loci : ∀ S : Finset T, Option (Fin n) → Finset (↥S → Fin n → ZMod N))
        (good : (T → Option (Fin n) → Fin n → ZMod N) → FinitePlace F → FullGrid (Fin n) N → Prop),
      0 < q ∧ c ≤ s ∧ 3 * (s.choose (g+1) * (Fintype.card (Option (Fin n))*Cinc)) < N^2 ∧
      3 * (s*s) < Fintype.card (Option (Fin n) → Fin n → ZMod N) ∧
      3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
        Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q^c ∧
      (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ accept w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w x, arch w x → rowHeight C 0 label x w.embedding ≤ (N:ℝ)^height) ∧
      (∀ w x, accept w x → ∀ (hx : chartKeep C 0 label x) j t,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock 0 label x j).toMul.left (hx j))‖ ≤
            (p : ℝ)^e₀) ∧
      (∀ S : Finset T, S.card = g+1 → ∀ a,
        (loci S a).card ≤ Cinc * N ^ (2 * (g + (g+1)*(g-1)))) ∧
      let incidence := (powersetCard (g+1) (univ : Finset T)).biUnion
        (fun S => incidenceSamples S (productLoci (loci S)))
      (∀ t ∉ incidence, Function.Injective t → ∀ v ∉ receivingPlaces F place, ∀ x,
        (univ.filter fun i => ¬ good t v (x + gridTorsionEmbed (Fin n) N (t i))).card ≤
          Fintype.card (Option (Fin n)) * g) ∧
      ∃ (a : InfinitePlace F → ℝ)
        (f : (T → Option (Fin n) → Fin n → ZMod N) → FinitePlace F → ℝ),
        (∀ w, 0 ≤ a w) ∧ (∀ t v, 0 ≤ f t v) ∧
        (∀ t ∉ incidence, Function.Injective t → ∀ q,
          coefficientCost q (f t) a ≤ H + (B + height * Real.log N) * d +
            Real.log (((d : ℝ) + 1)^Fintype.card (Unit ⊕ (Option (Fin n) × J)))) ∧
        (∀ w x, arch w x → ∀ z, family x z → ‖w.embedding z‖ ≤ Real.exp (a w)) ∧
        ∀ t ∉ incidence, Function.Injective t → ∀ v ∉ receivingPlaces F place,
          ∀ x, good t v x → ∀ z, family x z → v z ≤ Real.exp (f t v) := by
  obtain ⟨q,accept,arch,hq,hc₀,hi,hp,ht,ha,hw,hh,hr,ho⟩ := zeroArchSelection sel
  obtain ⟨loci,hl,cert⟩ := ho (T := T)
  let incidence := (powersetCard (g+1) (univ : Finset T)).biUnion
    (fun S => incidenceSamples S (productLoci (loci S)))
  obtain ⟨good,count,fin⟩ := otherAcceptance C 0 label (receivingPlaces F place)
    g incidence (H₀ * (1 + Real.log N)) G B budget cert
  let valid := fun t => t ∉ incidence ∧ Function.Injective t
  obtain ⟨a,f,ha₀,hf,cost,harch,hfin⟩ := zeroGridEval C label P d height H B hd hc
    (receivingPlaces F place) arch (fun t : Subtype valid => good t.val) hh
    (fun t => fin t.val t.property.1 t.property.2) family he
  refine ⟨q,accept,arch,loci,good,hq,hc₀,hi,hp,ht,ha,hw,hh,hr,hl,count,a,
    fun t => if h : valid t then f ⟨t,h⟩ else 0,ha₀,?_,?_,harch,?_⟩
  · intro t v
    by_cases h : valid t
    · simpa only [dif_pos h] using hf ⟨t,h⟩ v
    · simp only [dif_neg h, Pi.zero_apply, le_refl]
  · intro t ht hinj q'
    simp only [dif_pos (show valid t from ⟨ht,hinj⟩)]
    exact cost ⟨t,ht,hinj⟩ q'
  · intro t ht hinj v hv x hx z hz
    simp only [dif_pos (show valid t from ⟨ht,hinj⟩)]
    exact hfin ⟨t,ht,hinj⟩ v hv x hx z hz

#print axioms zeroGridSample
end Q484.PositiveSection
