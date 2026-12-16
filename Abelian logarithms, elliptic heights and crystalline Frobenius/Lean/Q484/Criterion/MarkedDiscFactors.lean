import Q484.General.JointBlockDifference
import Q484.Criterion.SelectedDiscAccept
import Q484.General.DiscRawRank
import Q484.PositiveSection.ZeroSpecializeFin
import Q484.PositiveSection.ZeroSpecializePresentation
import Q484.PositiveSection.ZeroSelectedFactorsAccept
import Q484.PositiveSection.ZeroWordPresentationMax
import Q484.Local.DiscParameterDegree

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Criterion
open Q484.PositiveSection Q484.Tensor
set_option maxHeartbeats 15000000
set_option maxRecDepth 4096

open Q484.Smooth Q484.Arch

theorem markedDiscFactors {K F : Type} [Field K] [NumberField K]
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
    [Fintype D] [Nonempty D] [DecidableEq D] [Fintype U]
    (idx : D × FullGrid (Fin n) N ≃ FullGrid (Fin n) N × ↥(jetIndices l order))
    (hidx : ∀ k i, (idx (k,i)).1 = i)
    (Hpoint Hrecv : ℝ) (hH : 0 ≤ Hpoint)
    (hpoint : ∀ x (hx : chartKeep C 0 label x), jointEnvelope (K := F)
      (fun z => ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock 0 label x j).toMul.left (hx j) = z) Hpoint)
    (hrecv : 0 ≤ Hrecv)
    (q₁ : ℕ) (accept₁ : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop)
    (hq₁ : 0 < q₁)
    (ht₁ : 3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
      Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q₁^c)
    (ha₁ : ∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ accept₁ w (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (receive : ∀ (v : ↥(receivingPlaces F place)) x, accept₁ v x → ∀ u, ∀ j ∈ jetIndices l order, ∀ m,
          v.val ((discLetter h C label i e Δ (q u) cut order x j).coeff m) ≤ Real.exp (receivingCost p Hrecv v.val))
    (fw : fullBallApproximation F)
    (n₀ bits : ℕ) (hn : n₀^2 ≤ Fintype.card T)
    (cost : ℝ) (hcost : 0 ≤ cost)
    (hcst : 1 + c * (((Fintype.card T:ℝ)+1)^c * (((Fintype.card T:ℝ)+1)^c + 1)) ≤ (2:ℝ)^cost)
    (Φ : Ideal (𝓞 F) → Equiv.Perm (FullGrid (Fin n) N))
    (x : ∀ w, Fin n → receiveField F p place w)
    (U₀ : Matrix (D × FullGrid (Fin n) N) (D × FullGrid (Fin n) N) F)
    (keep : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop) [∀ w, DecidablePred (keep w)]
    (M prec L X : ℝ) (hs : (2:ℝ)^(-40*prec) ≤ M) (hL : 0 ≤ L) (hm : M ≤ (2:ℝ)^L)
    (hx : ∀ w i, ‖x w i‖ ≤ X)
    :
    let d := cut + order + (d₀ + (cut + order)*b₀)
    let H₁ := zeroDiscHeight J n l cut order
      (zeroWordHeight (Unit ⊕ (Option (Fin n) × J)) l (cut+order) d₀ b₀ Hq Hw)
    let degree := 2*(cut+order)+cut
    let H := H₁ + Real.log (((degree+1)^Fintype.card (Fin n ⊕ (Fin n × Fin n)) : ℕ) : ℝ)
    let jet := fun u x j => zeroSpecialize (discLetter h C label i e Δ (q u) cut order x j)
    let marked := fun u => letterCoeff (q u) ∘ letterCoordinates C Q label i e Δ
    let Z := fun u => shiftedJet (jetIndices l order) idx 1 (marked u) * U₀
    let val := fun w u y j => algebraMap F (receiveField F p place w) (marked u y j)
    ∀ (hb : ballThreshold F + Fintype.card T *
      (H + (Hpoint + Real.log N)*d + Real.log (((d:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × J)))) ≤ bits * Real.log 2)
    (hz : ∀ w u i j, ‖algebraMap F (receiveField F p place w) (Z u i j)‖ ≤ M)
    (hbound : max 1 (max ((2:ℝ)^bits)
      ((2:ℝ)^(Hrecv / Real.log 2) * ((Fintype.card T).factorial:ℝ)^c)) *
      (max 1 X)^degree ≤ (2:ℝ)^L)
    (hclose : ∀ w u y, keep w (Φ w.val y) → ∀ j, (∑ t, j t) ≤ order →
      ‖MvPolynomial.eval (x w) (MvPolynomial.map (algebraMap F (receiveField F p place w))
        (jet u (Φ w.val y) j)) - val w u y j‖ ≤ (2:ℝ)^(-40*prec))
    ,
    let G := FullGrid (Fin n) N
    let W := primesOverFinset place (𝓞 F)
    let raw := fun u => shiftedJet (jetIndices l order) idx 1 (jet u)
    let π := fun v => shiftPerm (jetIndices l order) idx (Φ v)
    let σ := fun w => algebraMap F (receiveField F p place w)
    let logSize := Real.log (((d:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × J)))
    let aMax := (H + height*Real.log N*d + logSize) / Real.log 2
    let hTotal := (H + (B + height*Real.log N)*d + logSize + Hrecv) / Real.log 2
    let e := ⌈L / (Real.log p / Real.log 2)⌉₊
    let m := 2*e + ⌈40*prec / (Real.log p / Real.log 2)⌉₊ + 1
    let C₀ := (Real.exp (ballThreshold F) * (p : ℝ) ^ m / (p : ℝ) ^ e)^2
    let heightBound := ((bits + hTotal + Real.log (((Fintype.card T).factorial : ℝ)^c) / Real.log 2 + cost) * Real.log 2 +
        (2*(e:ℝ)*Real.log p + Real.log (max 1 ((Fintype.card (D × G):ℝ)*C₀))) + Real.log 2)
    let Y := ((Fintype.card T:ℝ)+1)^c
    let maxCoeff := ((2:ℝ)^aMax + c * (Y * ((2:ℝ)^aMax * Y + 1))) + Fintype.card (D × G) * C₀
    ∃ corr : Matrix (D × G) (D × G) F, ∃ lift : Ideal (𝓞 F) → U → Matrix (D × G) (D × G) F,
    let out : ↥W → U → Matrix (D × G) (D × G) (MvPolynomial (Fin n) F) := fun (w : ↥W) u =>
      waveShear (π w.val) (raw u) * (waveShear (π w.val) corr).map MvPolynomial.C +
        (lift w.val u).map MvPolynomial.C
    (1 - corr).rank * n₀ ≤ 2 * c * Fintype.card (D × G) ∧
    jointEnvelope (K := F) (fun z => ∃ w u i j d, (out w u i j).coeff d = z) heightBound ∧
    (∀ w u i j, (out w u i j).totalDegree ≤ degree) ∧
    (∀ (w : InfinitePlace F) v u i j d, ‖w.embedding ((out v u i j).coeff d)‖ ≤ maxCoeff) ∧
    (∃ J₀ : Ideal (𝓞 F), J₀ ≠ ⊥ ∧ normalizedLogNorm J₀ ≤ heightBound ∧
      (∀ w u i j d, IdealClears J₀ ((out w u i j).coeff d)) ∧
      (∀ (τ : F →ₐ[ℚ] ℂ) w u i j d, ‖τ ((out w u i j).coeff d)‖ ≤ maxCoeff) ∧
      ∀ (τ : F →+* ℂ) w u i j,
        (∑ d ∈ (out w u i j).support, ‖τ ((out w u i j).coeff d)‖) ≤
          ((degree:ℝ)+1)^Fintype.card (Fin n) * maxCoeff) ∧
    ∀ (w : ↥W) u, (lift w.val u).rank ≤
      (Finset.univ.filter (fun y => ¬ keep w (Φ w.val y))).card * Fintype.card D +
        (1 - U₀).rank + (1 - corr).rank ∧
      ∀ i j, localPair M ((2:ℝ)^(-40*prec)) (σ w (Z u i j))
        (MvPolynomial.eval (x w) (MvPolynomial.map (σ w) (out w u i j))) := by
  intro d H₁ degree H jet marked Z val hb hz hbound hclose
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
  obtain ⟨corr,lift,hr,henv,hdegree,hinf,hideal,hpair⟩ :=
    selectedDiscAccept C Q label place p sel hsize hg hTor hcg R d H B hd' hc' hpos ha'
    budget order idx hidx jet he' degree hdeg Hpoint Hrecv hH hpoint hrecv
    q₁ accept₁ hq₁ ht₁ ha₁ (fun v y hy u j hj =>
      zeroSpecializeFin v.val _ (Real.exp_pos _).le (receive v y hy u j hj))
    fw n₀ bits hn hb cost hcost hcst Φ x Z val keep M prec L X
    hs hL hm hx hz hbound hclose
  refine ⟨corr,lift,hr,henv,hdegree,hinf,hideal,?_⟩
  intro w u
  refine ⟨(Q484.General.rank_map_lower (algebraMap F (receiveField F p place w)) _).trans ((hpair w u).1.trans (Nat.add_le_add_right ?_ _)), (hpair w u).2⟩
  exact Q484.General.disc_raw_rank order idx hidx (algebraMap F (receiveField F p place w))
    (Φ w.val) (keep w) marked (fun a y j => MvPolynomial.eval (x w)
      (MvPolynomial.map (algebraMap F (receiveField F p place w)) (jet a (Φ w.val y) j))) U₀ u

end Q484.Criterion

