import Q484.PositiveSection.ZeroGridSelected
import Q484.PositiveSection.ZeroGridRow
import Q484.PositiveSection.ZeroShiftedCut
import Q484.PositiveSection.ZeroGridSample
import Q484.Local.PlaceSelection

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.PositiveSection
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

open Q484.Smooth Q484.Arch

theorem zeroSelectedFactors {K F : Type} [Field K] [NumberField K]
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
    {D U V : Type} {l : ℕ} (order : ℕ)
    (idx : D × FullGrid (Fin n) N ≃ FullGrid (Fin n) N × ↥(jetIndices l order))
    (hidx : ∀ k i, (idx (k,i)).1 = i)
    (jet : U → FullGrid (Fin n) N → (Fin l → ℕ) → MvPolynomial V F)
    (he : ∀ x z, (∃ u j m, (jet u x j).coeff m = z) → z = 0 ∨
      ∃ j, MvPolynomial.eval (zeroTupleCoord C label x) (P j) = z)
    (degree : ℕ) (hdeg : ∀ u x j, (jet u x j).totalDegree ≤ degree)
    (Hpoint Hrecv : ℝ) (hH : 0 ≤ Hpoint)
    (hpoint : ∀ x (hx : chartKeep C Q label x), jointEnvelope (K := F)
      (fun z => ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock Q label x j).toMul.left (hx j) = z) Hpoint)
    (receive : ∀ accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop,
      (∀ w x, accept w x → ∀ (hx : chartKeep C 0 label x) j t,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock 0 label x j).toMul.left (hx j))‖ ≤ (p : ℝ)^e₀) →
      ∃ r : FinitePlace F → ℝ, (∀ w, 0 ≤ r w) ∧
        (∀ t : Finset (FinitePlace F), (∑ w ∈ t, r w / Module.finrank ℚ F) ≤ Hrecv) ∧
        ∀ (v : ↥(receivingPlaces F place)) x, accept v x → ∀ u, ∀ j ∈ jetIndices l order, ∀ m,
          v.val ((jet u x j).coeff m) ≤ Real.exp (r v.val)) :
    let raw := fun u => shiftedJet (jetIndices l order) idx 1 (jet u)
    let L := Real.log (((d : ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × J)))
    ∃ (S : Finset (FullGrid (Fin n) N))
      (good : FinitePlace F → FullGrid (Fin n) N → Prop)
      (arch : InfinitePlace F → FullGrid (Fin n) N → Prop)
      (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ),
      S.Nonempty ∧ S.card = Fintype.card T ∧
      (∀ v x, (S.filter fun y => ¬ good v (x+y)).card ≤ c) ∧
      (∀ w x, (S.filter fun y => ¬ arch w (x+y)).card ≤ c) ∧
      (∀ x, jointEnvelope (K := F) (fun z => ∃ u k t m, (raw u (k,x) (t,x)).coeff m = z)
        (H + (Hpoint + Real.log N)*d + L)) ∧
      (∀ u (i j : D × FullGrid (Fin n) N), i.2 ≠ j.2 → raw u i j = 0) ∧
      (∀ (v : FinitePlace F) u m x, good v x → ∀ k t, v ((raw u (k,x) (t,x)).coeff m) ≤ (2:ℝ)^b v) ∧
      (∀ (w : InfinitePlace F) u m x, arch w x → ∀ k t,
        ‖w.embedding ((raw u (k,x) (t,x)).coeff m)‖ ≤ (2:ℝ)^aa w) ∧
      (∀ u i j, (raw u i j).totalDegree ≤ degree) ∧
      (∀ v, 0 ≤ b v) ∧ (∀ w, 0 ≤ aa w) ∧
      ∀ t, coefficientCost t b aa ≤ (H + (B + height*Real.log N)*d + L + Hrecv) / Real.log 2 := by
  intro raw L
  let family := fun x z => ∃ u j m, (jet u x j).coeff m = z
  obtain ⟨S,good,arch,a,f,hs,hcard,hf,ha,ha₀,hf₀,cost,av,fv,hrecv⟩ :=
    zeroGridSelected C Q label place p sel hsize hg hTor hcg P d H B hd hc budget family he
  obtain ⟨r,hr,rc,rv⟩ := receive (fun w => good w.val) hrecv
  have hrow := zeroGridRowFromMarked C Q label P d H hd hc family he hH hpoint
  refine ⟨S,good,arch,fun v => (f v + r v) / Real.log 2,fun w => a w / Real.log 2,
    hs,hcard,hf,ha,?_⟩
  exact zeroShiftedCut order idx hidx jet _ _ Hrecv (receivingPlaces F place) f r a good arch
    degree hrow hf₀ hr ha₀ cost (fun t => by simpa [coefficientCost] using rc t)
    fv (fun v hv => rv ⟨v,hv⟩) av hdeg

#print axioms zeroSelectedFactors
end Q484.PositiveSection
