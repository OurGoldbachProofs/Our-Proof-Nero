import Q484.Local.SampledLettersRate
import Q484.MovingCompare.GroupExpense
import Q484.PositiveSection.LetterFiniteBudgetRate
import Q484.PositiveSection.LetterGoodArchCost

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.PositiveSection
open Q484.Local Q484.Geometry Q484.Readout Q484.Smooth Q484.Division Q484.AddChange NumberField
open Q484.MovingCompare Finset

set_option maxHeartbeats 6200000 in
theorem letterSampledOptionRate {K F J A I D S : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (chart : RegularChart E.total base ρ) (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (hn : ¬p ∣ N)
    [Fintype S] [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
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
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥(receivingPlaces F place)) x, accept v x → good f v.val x) →
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ (receivingPlaces F place), ∀ x,
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ Fintype.card J * g) →
    ∀ (B : ℕ) (H : ℝ), 0 ≤ H → ballThreshold F + Fintype.card P * H ≤ B * Real.log 2 →
    ∀ (raw : S → Matrix (I × D) (I × D) F),
    (∀ i, jointEnvelope (K := F) (fun z => ∃ u k r, raw u (i,k) (i,r) = z) H) →
    (∀ u (i j : I × D), i.1 ≠ j.1 → raw u i j = 0) →
    ∀ (src : I → FullGrid (Fin n) N) (den : FullGrid (Fin n) N → Ideal (𝓞 F)),
    (∀ x, maximalRow chart Q label x (den x)) →
    ∀ (bits d a b₀ j₀ e m₀ : ℕ), 0 < b₀ →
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
    (∀ f ∉ incidence, Function.Injective f →
      (∀ (v : ↥(receivingPlaces F place)) i, good f v.val i →
        ∀ (hx : chartKeep chart Q label (src i)) j t,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm v))
          (sectionValue chart.U (chart.coord t) (gridBlock Q label (src i) j).toMul.left
            (hx j))‖ ≤ (p:ℝ)^e) ∧
      ∃ weight : FinitePlace F → ℝ, (∀ v, 0 ≤ weight v) ∧
        (∀ q, coefficientCost q weight (fun _ => 0) ≤ Hf) ∧
        (∀ v ∉ receivingPlaces F place, ∀ i, good f v i → chartKeep chart Q label (src i) →
          v (((src i).1.val : F) / N) ≤ Real.exp (weight v)) ∧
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
    ∃ U : Matrix (I × D) (I × D) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (I × D) : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, ((fun s : Option S => Option.elim s (1 : Matrix (I × D) (I × D) F) raw) i * U) j k = z) height ∧
      (∀ v i j k, ‖algebraMap F (receiveField F p place v) (((fun s : Option S => Option.elim s (1 : Matrix (I × D) (I × D) F) raw) i * U) j k)‖ ≤
        max ((2:ℝ)^B) ((2:ℝ)^((((d : ℝ) + a * (j₀ : ℝ)) * e * Real.log p + j₀ * Real.log b₀ + j₀ * Real.log j₀) / Real.log 2 + bits) * (T.factorial:ℝ)^c)) ∧
      (∀ (τ : F →+* ℂ) i j k, ‖τ (((fun s : Option S => Option.elim s (1 : Matrix (I × D) (I × D) F) raw) i * U) j k)‖ ≤
        (2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) ∧
      ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ normalizedLogNorm J ≤ height ∧
      (∀ i j k, IdealClears J (((fun s : Option S => Option.elim s (1 : Matrix (I × D) (I × D) F) raw) i * U) j k)) ∧
      ∀ {n l length : ℕ} {x budget bound : ℝ} (digits : Fin (n*l) × Bool → ℤ → List (Option S)),
        (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t u).length ≤ length) →
        ((Fintype.card (I × D) : ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^length ≤ bound →
        (length : ℝ) * height ≤ budget * Real.log 2 →
        Nonempty (WordSize (n := n) (l := l) x (fun i => (fun s : Option S => Option.elim s (1 : Matrix (I × D) (I × D) F) raw) i * U) digits budget bound) := by
  intro incidence hrecv hother B H hh hb raw hrow block src den hden bits d a b₀ j₀ e m₀
    hb₀ clear U₀ δ₀ r M₁ Hf Ha X δ hU hr₀ hr₁ hM he hX ha hδ hheight hraw hfin
    card aMax Hbudget extra
  obtain ⟨aa,haa,harch,hmax,hcost⟩ := letterGoodArchCost chart Q label src raw arch
    d j₀ bits m₀ U₀ δ₀ r M₁ X δ hX hr₀ hr₁ hM hU hδ hheight hraw
  let Z := fun s : Option S => Option.elim s (1 : Matrix (I × D) (I × D) F) raw
  have env (i : I) : jointEnvelope (K := F) (fun z => ∃ u k r, Z u (i,k) (i,r) = z) H := by
    obtain ⟨b,a',hb',ha',hf',hi',hc'⟩ := hrow i
    refine ⟨b,a',hb',ha',?_,?_,hc'⟩
    · rintro v _ ⟨u,k,t,rfl⟩
      cases u with
      | some u => exact hf' v _ ⟨u,k,t,rfl⟩
      | none =>
        change v ((1 : Matrix (I × D) (I × D) F) (i,k) (i,t)) ≤ _
        rw [Matrix.one_apply]
        split
        · rw [map_one]; exact Real.one_le_exp (hb' v)
        · rw [map_zero]; exact (Real.exp_pos _).le
    · rintro v _ ⟨u,k,t,rfl⟩
      cases u with
      | some u => exact hi' v _ ⟨u,k,t,rfl⟩
      | none =>
        change ‖v.embedding ((1 : Matrix (I × D) (I × D) F) (i,k) (i,t))‖ ≤ _
        rw [Matrix.one_apply]
        split
        · rw [map_one, norm_one]; exact Real.one_le_exp (ha' v)
        · rw [map_zero, norm_zero]; exact (Real.exp_pos _).le
  refine sampled_letters_rate p place ((((d : ℝ) + a * (j₀ : ℝ)) * e * Real.log p + j₀ * Real.log b₀ + j₀ * Real.log j₀) / Real.log 2 + bits) fw R hr hsz hN hg hA₀ embed loci hbad (receivingPlaces F place)
    c q hq hc hcg hi hp ht accept arch good ha₀ hw hrecv hother B H hh hb Z env ?_
    aa aMax extra Hbudget haa hmax (by unfold extra; positivity) (group_extra _ _) ?_ ?_
  · intro u i j hij
    cases u with
    | some u => exact block u i j hij
    | none =>
      change (1 : Matrix (I × D) (I × D) F) i j = 0
      exact Matrix.one_apply_ne (fun h => hij (congrArg Prod.fst h))
  · intro l u i h k t
    cases u with
    | some u => exact harch l u i (by simpa using h) k t
    | none =>
      change ‖l.embedding ((1 : Matrix (I × D) (I × D) F) (i,k) (i,t))‖ ≤ _
      rw [Matrix.one_apply]
      split
      · rw [map_one, norm_one]; exact Real.one_le_rpow (by norm_num) (haa l)
      · rw [map_zero, norm_zero]; positivity
  intro f hf hfi
  obtain ⟨hrcv,weight,hw₀,hw₁,ht₀,hz⟩ := hfin f hf hfi
  let bad := fun v => univ.filter fun i => ¬ good f v i
  have hg' (v i) : i ∉ bad v ↔ good f v i := by simp [bad]
  obtain ⟨b,hrate,hb',hc',hr'⟩ := letterFiniteBudgetRate chart Q label p place hn raw bad src den
    hden hb₀ clear weight Hf hw₀ hw₁ aa m₀ card U₀ δ₀ r M₁ Hf Ha X hU hr₀ hr₁ hM
    le_rfl he hX ha hcost (fun v i h => hrcv v i ((hg' _ _).mp h))
    (fun v hv i h => ht₀ v hv i ((hg' _ _).mp h)) (fun v hv i h => hz v hv i ((hg' _ _).mp h))
  refine ⟨b,hrate,hb',hc',?_⟩
  intro v u i h k t
  cases u with
  | some u => exact hr' v u i ((hg' _ _).mpr h) k t
  | none =>
    change v ((1 : Matrix (I × D) (I × D) F) (i,k) (i,t)) ≤ _
    rw [Matrix.one_apply]
    split
    · rw [map_one]; exact Real.one_le_rpow (by norm_num) (hb' v)
    · rw [map_zero]; positivity

end Q484.PositiveSection

