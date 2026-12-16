import Q484.PositiveSection.LetterSampledOptionRate
import Q484.PositiveSection.LetterGoodFiniteRatio
import Q484.MovingCompare.PresentedRows
import Q484.Local.ReceivingPredicate

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.PositiveSection
open Q484.Local Q484.Geometry Q484.Readout Q484.Smooth Q484.Division Q484.AddChange NumberField
open Q484.MovingCompare Finset

set_option Elab.async false
set_option maxHeartbeats 6200000 in
theorem letterAcceptedOptionRate {K F J A I S σ : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (chart : RegularChart E.total base ρ) (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (hn : ¬p ∣ N)
    [Fintype S] [Fintype J] [DecidableEq J]
    [AddCommGroup A] [Fintype A] [DecidableEq A] [AddCommGroup I] [Fintype I] [DecidableEq I]
    {P : Type} [Fintype P] [Nonempty P] [DecidableEq P]
    (fw : complexBallApproximation F) (R : ℝ) (hr : 1 ≤ R)
    (hsz : Fintype.card P = ⌈R^31⌉₊^2) {g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hA₀ : Fintype.card A = N ^ (2*g)) (embed : (J → A) ↪ I)
    (loci : ∀ K : Finset P, J → Finset (↥K → A))
    (hbad : ∀ K : Finset P, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
     (c q : ℕ)
    (hq : 0 < q) (hc : c ≤ Fintype.card P) (hcg : Fintype.card J * g ≤ c)
    (hi : 3 * ((Fintype.card P).choose (g+1) * (Fintype.card J * C)) < N^2)
    (hp : 3 * (Fintype.card P * Fintype.card P) < Fintype.card (J → A))
    (ht : 3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) * Fintype.card I) *
      (Fintype.card P).choose c) < q^c)
    (accept : ↥(receivingPlaces F place) → I → Prop) (arch : (InfinitePlace F) → I → Prop)
    (good : (P → J → A) → (FinitePlace F) → I → Prop)
    (ha₀ : ∀ v x, (univ.filter fun a : J → A => ¬ accept v (x + embed a)).card * q ≤
      Fintype.card (J → A))
    (hw : ∀ w x, (univ.filter fun a : J → A => ¬ arch w (x + embed a)).card * q ≤
      Fintype.card (J → A)) :
    let incidence := (powersetCard (g+1) (univ : Finset P)).biUnion
      (fun K => incidenceSamples K (productLoci (loci K)))
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ (receivingPlaces F place), ∀ x,
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ Fintype.card J * g) →
    ∀ (B : ℕ) (H : ℝ), 0 ≤ H → ballThreshold F + Fintype.card P * H ≤ B * Real.log 2 →
    ∀ {l : ℕ} (jets : Finset (Fin l → ℕ)) (ii : F) (bits d : ℕ)
      (rad : I → (F →+* ℂ) → ℝ)
      (coords : I → (F →+* ℂ) → (Fin l → ℂ) → σ → ℂ)
      (raw : S → Matrix (I × ↥jets) (I × ↥jets) F),
    (∀ u, jetPresentation jets (Equiv.refl _) 1 ii bits d rad coords (raw u)) →
    (∀ i, jointEnvelope (K := F) (fun z => ∃ u x y, x.1 = i ∧ raw u x y = z) H) →
    ∀ (src : I → FullGrid (Fin n) N) (den : FullGrid (Fin n) N → Ideal (𝓞 F)),
    (∀ x, maximalRow chart Q label x (den x)) →
    ∀ (a b₀ j₀ e m₀ : ℕ), 0 < b₀ →
    (∀ u i k r, IdealClears (letterIdeal (den (src i)) bits d a b₀ j₀)
      (raw u (i,k) (i,r))) →
    ∀ (U₀ δ₀ r M₁ Hf Ha X : ℝ) (δ : S → ℂ),
    0 ≤ U₀ → 0 < r → r ≤ 1 → 1 ≤ M₁ → (e:ℝ)*Real.log p ≤ Hf → 0 ≤ X → X ≤ Ha →
    (∀ u, ‖δ u‖ ≤ δ₀) →
    (∀ (l : InfinitePlace F) i, arch l i → rowHeight chart Q label (src i) l.embedding ≤
      2 * Real.exp X) →
    (∀ u (ψ : F →+* ℂ) i k s, ‖ψ (raw u (i,k) (i,s))‖ ≤
      (((d:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
        (U₀ * Real.exp ‖δ u‖ + 2/(2:ℝ)^bits)) *
        ((rowHeight chart Q label (src i) ψ * 2^n)^d /
        rowGridRadius chart Q label (src i) ψ r M₁ m₀ ^ j₀)) →
    (∀ (v : ↥(receivingPlaces F place)) i, accept v i →
        ∀ (hx : chartKeep chart Q label (src i)) j t,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm v))
          (sectionValue chart.U (chart.coord t) (gridBlock Q label (src i) j).toMul.left
            (hx j))‖ ≤ (p:ℝ)^e) →
    (∀ f ∉ incidence, Function.Injective f →
      ∃ weight : FinitePlace F → ℝ, (∀ v, 0 ≤ weight v) ∧
        (∀ q, coefficientCost q weight (fun _ => 0) ≤ Hf - Real.log N) ∧
        (∀ v ∉ receivingPlaces F place, ∀ i, good f v i →
          ∀ (h : chartKeep chart Q label (src i)) j t,
          v (sectionValue chart.U (chart.coord t) (gridBlock Q label (src i) j).toMul.left (h j)) ≤
            Real.exp (weight v))) →
    let card := Fintype.card (Unit ⊕ (Option (Fin n) × ρ))
    let aMax := (letterArchCost d j₀ bits n card m₀ U₀ δ₀ r M₁ + ((d:ℝ)+j₀*m₀)*X)/Real.log 2
    let Hbudget := 2*letterCost bits d a b₀ j₀ n card m₀ U₀ δ₀ r M₁ Hf Ha / Real.log 2
    let extra := ((c + Fintype.card P*c + (Fintype.card P*c+1) : ℕ) : ℝ)
    let T := Fintype.card P
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + extra) * Real.log 2
    ∃ U : Matrix (I × ↥jets) (I × ↥jets) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (I × ↥jets) : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, ((fun s : Option S => Option.elim s (1 : Matrix (I × ↥jets) (I × ↥jets) F) raw) i * U) j k = z) height ∧
      (∀ v i j k, ‖algebraMap F (receiveField F p place v) (((fun s : Option S => Option.elim s (1 : Matrix (I × ↥jets) (I × ↥jets) F) raw) i * U) j k)‖ ≤
        max ((2:ℝ)^B) ((2:ℝ)^((((d : ℝ) + a * (j₀ : ℝ)) * e * Real.log p + j₀ * Real.log b₀ + j₀ * Real.log j₀) / Real.log 2 + bits) * (T.factorial:ℝ)^c)) ∧
      (∀ (τ : F →+* ℂ) i j k, ‖τ (((fun s : Option S => Option.elim s (1 : Matrix (I × ↥jets) (I × ↥jets) F) raw) i * U) j k)‖ ≤
        (2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) ∧
      ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ normalizedLogNorm J ≤ height ∧
      (∀ i j k, IdealClears J (((fun s : Option S => Option.elim s (1 : Matrix (I × ↥jets) (I × ↥jets) F) raw) i * U) j k)) ∧
      ∀ {n l length : ℕ} {x budget bound : ℝ} (digits : Fin (n*l) × Bool → ℤ → List (Option S)),
        (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t u).length ≤ length) →
        ((Fintype.card (I × ↥jets) : ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^length ≤ bound →
        (length : ℝ) * height ≤ budget * Real.log 2 →
        Nonempty (WordSize (n := n) (l := l) x (fun i => (fun s : Option S => Option.elim s (1 : Matrix (I × ↥jets) (I × ↥jets) F) raw) i * U) digits budget bound) := by
  intro incidence hother B H hh hb l jets ii bits d rad coords raw hpresent henvelope src den hden
    a b₀ j₀ e m₀ hb₀ clear U₀ δ₀ r M₁ Hf Ha X δ hU hr₀ hr₁ hM he hX ha hδ hheight
    hraw hrecv hfin
  obtain ⟨hrow,block⟩ := presented_rows jets ii bits d rad coords raw H hpresent henvelope
  let recv := receivingPlaces F place
  refine letterSampledOptionRate chart Q label p place hn fw R hr hsz hN hg hA₀ embed loci hbad c q
    hq hc hcg hi hp ht accept arch (receivingPredicate recv accept good) ha₀ hw
    (receivingPredicate_hrecv recv accept good incidence)
    (receivingPredicate_hother recv accept good incidence embed _ hother)
    B H hh hb raw hrow block src den hden bits d a b₀ j₀ e m₀ hb₀ clear U₀ δ₀ r M₁ Hf Ha X δ
    hU hr₀ hr₁ hM he hX ha hδ hheight hraw ?_
  intro f hf hfi
  obtain ⟨weight,hpos,hcost,hz⟩ := hfin f hf hfi
  obtain ⟨w,hw₀,hw₁,hw₂,hw₃⟩ := letterGoodFiniteRatio N weight _ hpos hcost
  refine ⟨fun v i h => hrecv v i ((receivingPredicate_recv recv accept good f v i).mp h),
    w, hw₀, fun s => (hw₁ s).trans (by linarith), fun v _ i _ _ => hw₃ v _, ?_⟩
  intro v hv i h hkeep j t
  exact (hz v hv i ((receivingPredicate_other recv accept good f v hv i).mp h) hkeep j t).trans
    (Real.exp_le_exp.mpr (hw₂ v))

end Q484.PositiveSection
#print axioms Q484.PositiveSection.letterAcceptedOptionRate
