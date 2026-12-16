import Q484.PositiveSection.ZeroGridSample
import Q484.Local.PlaceSelection

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.PositiveSection
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

theorem zeroGridSelectedMax {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal] (p : ℕ) [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {g s c e₀ height Cinc : ℕ} {H₀ G : ℝ}
    (sel : gridSelection (E := E) C Q label place p g s c e₀ height Cinc H₀ G)
    {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    (hsize : Fintype.card T = s) (hg : 0 < g)
    (hTor : Fintype.card (Fin n → ZMod N) = N^(2*g))
    (hcg : Fintype.card (Option (Fin n)) * g ≤ c) {I : Type*}
    (P : I → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
    (d : ℕ) (H B : ℝ) (hd : ∀ j, (P j).totalDegree ≤ d)
    (hc : jointEnvelope (K := F) (fun z => ∃ j a, (P j).coeff a = z) H)
    (budget : H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
      ((Fintype.card T).choose (g+1) : ℝ) * G ≤ B - Real.log N)
    (family : FullGrid (Fin n) N → F → Prop)
    (he : ∀ x z, family x z → z = 0 ∨
      ∃ j, MvPolynomial.eval (zeroTupleCoord C label x) (P j) = z) :
    ∃ (S : Finset (FullGrid (Fin n) N))
      (good : FinitePlace F → FullGrid (Fin n) N → Prop)
      (arch : InfinitePlace F → FullGrid (Fin n) N → Prop)
      (a : InfinitePlace F → ℝ) (f : FinitePlace F → ℝ),
      S.Nonempty ∧ S.card = Fintype.card T ∧
      (∀ v x, (S.filter fun y => ¬ good v (x+y)).card ≤ c) ∧
      (∀ w x, (S.filter fun y => ¬ arch w (x+y)).card ≤ c) ∧
      (∀ w, 0 ≤ a w) ∧ (∀ v, 0 ≤ f v) ∧
      (∀ q, coefficientCost q f a ≤ H + (B + height * Real.log N) * d +
        Real.log (((d : ℝ) + 1)^Fintype.card (Unit ⊕ (Option (Fin n) × J)))) ∧
      (∀ w x, arch w x → ∀ z, family x z → ‖w.embedding z‖ ≤ Real.exp (a w)) ∧
      (∀ v ∉ receivingPlaces F place, ∀ x, good v x → ∀ z, family x z → v z ≤ Real.exp (f v)) ∧
      (∀ w x, arch w x → rowHeight C 0 label x w.embedding ≤ (N:ℝ)^height) ∧
      (∀ w : ↥(receivingPlaces F place), ∀ x, good w.val x →
        ∀ (hx : chartKeep C 0 label x) j t,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock 0 label x j).toMul.left (hx j))‖ ≤
            (p : ℝ)^e₀) := by
  subst s
  obtain ⟨q,accept,arch,loci,good,hq,hc₀,hi,hp,ht,ha,hw,hheight,hr,hl,count,
    a,f,ha₀,hf,cost,harch,hfin⟩ :=
    zeroGridSample C Q label place p sel (T := T) P d H B hd hc budget family he
  let recv := receivingPlaces F place
  let allGood := fun t (v : FinitePlace F) x =>
    if hv : v ∈ recv then accept ⟨v,hv⟩ x else good t v x
  have hs := placeSelection (NeZero.pos N) hg hTor (gridTorsionEmbed (Fin n) N)
    loci hl recv c q hq hc₀ hcg hi hp ht accept arch allGood ha hw
  obtain ⟨t,S,ht₀,hi₀,_,hne,hcard,hbad,hbad'⟩ := hs
    (fun _ _ _ w x hx => by simpa only [allGood, dif_pos w.property] using hx)
    (fun t ht hinj v hv x => by
      simpa only [allGood, dif_neg hv] using count t ht hinj v hv x)
  refine ⟨S,allGood t,arch,a,f t,hne,hcard,hbad,hbad',ha₀,hf t,cost t ht₀ hi₀,harch,?_,hheight,?_⟩
  · intro v hv x hx
    apply hfin t ht₀ hi₀ v hv x
    simpa only [allGood, recv, dif_neg hv] using hx
  · intro w x hx
    apply hr w x
    simpa only [allGood, recv, dif_pos w.property] using hx

#print axioms zeroGridSelectedMax
end Q484.PositiveSection

