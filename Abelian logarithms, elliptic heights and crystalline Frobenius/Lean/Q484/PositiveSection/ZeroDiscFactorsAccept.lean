import Q484.PositiveSection.ZeroSpecializeFin
import Q484.PositiveSection.ZeroSpecializePresentation
import Q484.PositiveSection.ZeroSelectedFactorsAccept
import Q484.PositiveSection.ZeroWordPresentationMax
import Q484.Local.DiscParameterDegree

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.PositiveSection
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

open Q484.Smooth Q484.Arch

theorem zeroDiscFactorsAccept {K F : Type} [Field K] [NumberField K]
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
    (hcg : Fintype.card (Option (Fin n)) * g ≤ c) (B : ℝ)
    (budget : H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
      ((Fintype.card T).choose (g+1) : ℝ) * G ≤ B - Real.log N)
    {D U : Type} {l : ℕ} (order : ℕ)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (cut : ℕ)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
    (W : Fin l → (Unit ⊕ (Option (Fin n) × J)) →
      MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
    (d₀ b₀ : ℕ) (Hq Hw : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d₀)
    (he : ∀ t j, (W t j).totalDegree ≤ b₀)
    (hc : jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) Hq)
    (hw : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) Hw)
    (hpA : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp Hq)
    (hwA : ∀ (ψ : F →+* ℂ) t j m, ‖ψ ((W t j).coeff m)‖ ≤ Real.exp Hw)
    (hG : 0 ≤ Hw)
    (hjet : ∀ x, chartKeep C 0 label x → ∀ j,
      algebraicJet (fun t => zeroWordD W t) (MvPolynomial.aeval (zeroTupleCoord C label x)) (MvPolynomial.X j) =
        letterCoordinates C 0 label i e Δ x j)
    (idx : D × FullGrid (Fin n) N ≃ FullGrid (Fin n) N × ↥(jetIndices l order))
    (hidx : ∀ k i, (idx (k,i)).1 = i)
    (Hpoint Hrecv : ℝ) (hH : 0 ≤ Hpoint)
    (hpoint : ∀ x (hx : chartKeep C 0 label x), jointEnvelope (K := F)
      (fun z => ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock 0 label x j).toMul.left (hx j) = z) Hpoint)
    (r : FinitePlace F → ℝ)
    (hr : ∀ w, 0 ≤ r w)
    (rc : ∀ t : Finset (FinitePlace F), (∑ w ∈ t, r w / Module.finrank ℚ F) ≤ Hrecv)
    (q₁ : ℕ) (accept₁ : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop)
    (hq₁ : 0 < q₁)
    (ht₁ : 3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
      Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q₁^c)
    (ha₁ : ∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ accept₁ w (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (receive : ∀ (v : ↥(receivingPlaces F place)) x, accept₁ v x → ∀ u, ∀ j ∈ jetIndices l order, ∀ m,
          v.val ((discLetter h C label i e Δ (q u) cut order x j).coeff m) ≤ Real.exp (r v.val)) :
    let d := cut + order + (d₀ + (cut + order)*b₀)
    let H₁ := zeroDiscHeight J n l cut order
      (zeroWordHeight (Unit ⊕ (Option (Fin n) × J)) l (cut+order) d₀ b₀ Hq Hw)
    let degree := 2*(cut+order)+cut
    let H := H₁ + Real.log (((degree+1)^Fintype.card (Fin n ⊕ (Fin n × Fin n)) : ℕ) : ℝ)
    let jet := fun u x j => zeroSpecialize (discLetter h C label i e Δ (q u) cut order x j)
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
      (∀ t, coefficientCost t b aa ≤ (H + (B + height*Real.log N)*d + L + Hrecv) / Real.log 2) ∧
      (∀ w, aa w ≤ (H + height*Real.log N*d + L) / Real.log 2) ∧
      ∀ v ∈ receivingPlaces F place, b v = r v / Real.log 2 := by
  intro d H₁ degree H jet raw L
  obtain ⟨P,hp,hc₁,ha,hev⟩ := zeroWordPresentationMax h C label i e Δ q cut order W d₀ b₀
    Hq Hw hd he hc hw hpA hwA hG hjet
  let jet₀ := fun u => discLetter h C label i e Δ (q u) cut order
  have hd₀ (u : U) (x : FullGrid (Fin n) N) (j : Fin l → ℕ) :
      (jet₀ u x j).totalDegree ≤ degree := by
    unfold jet₀ discLetter
    split
    · exact discParameterDegree h _ cut order _ j
    · simp
  obtain ⟨R,hd',hc',ha',he'⟩ := zeroSpecializePresentation jet₀ (zeroTupleCoord C label) P
    d degree H₁ hp hc₁ ha hev hd₀
  have hpos : 0 ≤ H := by
    obtain ⟨f,a,hf,ha',_,_,cost⟩ := hc'
    refine le_trans ?_ (cost ∅)
    simp only [coefficientCost,Finset.sum_empty,zero_add]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (ha' w)
  have hdeg (u : U) (x : FullGrid (Fin n) N) (j : Fin l → ℕ) :
      (jet u x j).totalDegree ≤ degree := by
    exact (zeroSpecialize_degree _).trans (hd₀ u x j)
  refine zeroSelectedFactorsAccept C Q label place p sel hsize hg hTor hcg R d H B hd' hc' hpos ha'
    budget order idx hidx jet he' degree hdeg Hpoint Hrecv hH hpoint r hr rc
    q₁ accept₁ hq₁ ht₁ ha₁ ?_
  intro v x hx u j hj
  exact zeroSpecializeFin v.val _ (Real.exp_pos _).le (receive v x hx u j hj)

#print axioms zeroDiscFactorsAccept
end Q484.PositiveSection


