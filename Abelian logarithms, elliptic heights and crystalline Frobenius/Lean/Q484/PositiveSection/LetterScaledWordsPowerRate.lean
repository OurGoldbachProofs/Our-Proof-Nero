import Q484.PositiveSection.LetterRates
import Q484.PositiveSection.LetterLocalCost
import Q484.PositiveSection.LetterScaleFactsPower
import Q484.PositiveSection.LetterAcceptedOptionRate
import Q484.MovingCompare.GroupSize

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.PositiveSection
open Q484.Local Q484.Geometry Q484.Readout Q484.Smooth Q484.Division Q484.AddChange NumberField
open Q484.MovingCompare Finset Q484.Scales Filter

set_option maxHeartbeats 1200000 in
private theorem letterRateWindow (T c B : ℕ) (A H r W : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ H) :
    let extra := ((c + T*c + (T*c+1) : ℕ) : ℝ)
    let arch := (2:ℝ)^A + c * (((T:ℝ)+1)^c * ((2:ℝ)^A * ((T:ℝ)+1)^c + 1))
    let height := (B + H + Real.log ((T.factorial:ℝ)^c) / Real.log 2 + extra) * Real.log 2
    (0 ≤ extra ∧
    1 + c * (((T:ℝ)+1)^c * (((T:ℝ)+1)^c + 1)) ≤ (2:ℝ)^extra ∧
    (((1:ℕ):ℝ) * arch + 1)^((1:ℕ) * (3 * 2^1)) ≤ (2:ℝ)^W ∧
    (((1 * (3 * 2^1)):ℕ):ℝ) * height ≤ W * Real.log 2) →
    max ((2:ℝ)^B) ((2:ℝ)^r * (T.factorial:ℝ)^c) ≤ (2:ℝ)^W ∧
    arch ≤ (2:ℝ)^W ∧ height ≤ W * Real.log 2 := by
  intro extra arch height hw
  obtain ⟨he,_,ha,hh⟩ := hw
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf : 1 ≤ (T.factorial:ℝ)^c := one_le_pow₀ (by exact_mod_cast (show 1 ≤ T.factorial from T.factorial_pos))
  have hfl := Real.log_nonneg hf
  have hH := hr.trans hr'
  have hheight : 0 ≤ height := by unfold height; positivity
  have hle : height ≤ W * Real.log 2 := by
    norm_num only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one] at hh
    linarith only [hh,hheight]
  have htot := le_of_mul_le_mul_right (show
    ((B:ℝ) + H + Real.log ((T.factorial:ℝ)^c) / Real.log 2 + extra) * Real.log 2 ≤
      W * Real.log 2 from hle) hl
  have hfp : 0 < (T.factorial:ℝ)^c := zero_lt_one.trans_le hf
  have hdiv := div_nonneg hfl hl.le
  refine ⟨max_le ?_ ?_, ?_, hle⟩
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [htot,hdiv,hH,he])
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
      Real.log_rpow (by norm_num)]
    have hb : 0 ≤ (B:ℝ) := by positivity
    have hsub : Real.log ((T.factorial:ℝ)^c) / Real.log 2 ≤ W - r := by
      linarith only [htot,hb,he,hr']
    linarith only [(div_le_iff₀ hl).mp hsub]
  · simp only [Nat.cast_one, one_mul] at ha
    have harch : 0 ≤ arch := by unfold arch; positivity
    exact (show arch ≤ arch + 1 by linarith).trans
      ((le_self_pow₀ (by linarith : 1 ≤ arch + 1) (by decide : (3 * 2^1 : ℕ) ≠ 0)).trans ha)

set_option maxHeartbeats 8800000 in
theorem letterScaledWordsPowerRate {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    {ρ : Type} [Fintype ρ] (n D₀ w a b₀ m₀ u power C₀ d₀ t z p e v k c : ℕ)
    [Fact p.Prime] (hC : k+65+1 ≤ C₀) (hd : d₀+2 ≤ C₀) (ht₀ : 2 ≤ t) (hb₀ : 0 < b₀)
    {H₀ M₁ A₀ F₀ : ℝ} (hH : 0 ≤ H₀) (hM : 1 ≤ M₁) (hA : 0 ≤ A₀) (hF : 0 ≤ F₀)
    (Z : ℝ) :
    ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let N := m j ^ power
    let j₀ := m j * ⌈R⌉₊^(k+65)
    let M := ⌈precision 0 (m j) (aux j) * R^((d₀+1:ℕ):ℝ)⌉₊
    let d := D₀ * (M+1)
    let card := Fintype.card (Unit ⊕ (Option (Fin n) × ρ))
    let bits := d * (card + w * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
    let U₀ := Real.exp (A₀*M)
    let δ₀ := F₀*precision 0 (m j) (aux j)
    let r := 1/R^u
    let H := letterCost bits d a b₀ j₀ n card m₀ U₀ δ₀ r M₁
      (H₀*(1+Real.log N)+Real.log N) (H₀*(1+Real.log N))
    let Hf := R^t
    ∀ {K F J A I S σ : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} 
    [NeZero N] {base : fieldSource K ⟶ E.total}
    (chart : RegularChart E.total base ρ) (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (hn : ¬p ∣ N)
    [Fintype S] [Fintype J] [DecidableEq J]
    [AddCommGroup A] [Fintype A] [DecidableEq A] [AddCommGroup I] [Fintype I] [DecidableEq I]
    {P : Type} [Fintype P] [Nonempty P] [DecidableEq P]
    (fw : complexBallApproximation F) (hdisc : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ Z*(m j:ℝ)^z)
    (hsz : Fintype.card P = ⌈R^31⌉₊^2) {g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hA₀ : Fintype.card A = N ^ (2*g)) (embed : (J → A) ↪ I)
    (loci : ∀ K : Finset P, J → Finset (↥K → A))
    (hbad : ∀ K : Finset P, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (q : ℕ)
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
      Fintype.card (J → A)),
    let incidence := (powersetCard (g+1) (univ : Finset P)).biUnion
      (fun K => incidenceSamples K (productLoci (loci K)))
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ (receivingPlaces F place), ∀ x,
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ Fintype.card J * g) →
    ∀ {l : ℕ} (jets : Finset (Fin l → ℕ)) (ii : F) 
      (rad : I → (F →+* ℂ) → ℝ)
      (coords : I → (F →+* ℂ) → (Fin l → ℂ) → σ → ℂ)
      (raw : S → Matrix (I × ↥jets) (I × ↥jets) F),
    (∀ u, jetPresentation jets (Equiv.refl _) 1 ii bits d rad coords (raw u)) →
    (∀ i, jointEnvelope (K := F) (fun z => ∃ u x y, x.1 = i ∧ raw u x y = z) H) →
    ∀ (src : I → FullGrid (Fin n) N) (den : FullGrid (Fin n) N → Ideal (𝓞 F)),
    (∀ x, maximalRow chart Q label x (den x)) →
    Fintype.card (I × ↥jets) ≤ 2^auxU k (m j) →
    (∀ u i k r, IdealClears (letterIdeal (den (src i)) bits d a b₀ j₀)
      (raw u (i,k) (i,r))) →
    ∀ (δ : S → ℂ),
    (∀ u, ‖δ u‖ ≤ δ₀) →
    (∀ (l : InfinitePlace F) i, arch l i → rowHeight chart Q label (src i) l.embedding ≤
      (N:ℝ)^v) →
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
    let W := (m j:ℝ)*R^((C₀+t+130:ℕ):ℝ)
    ∃ U : Matrix (I × ↥jets) (I × ↥jets) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (I × ↥jets) : ℝ) * (2 * (c:ℝ)) ∧
      letterRates p place W (fun i : Option S => Option.elim i 1 raw * U) ∧
      ∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List (Option S)),
        (∀ t' y, (digits t' y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => Option.elim i 1 raw * U) digits W ((2:ℝ)^W)) := by
  filter_upwards [scale.m_top.eventually (letterScaleFactsPower (k+65) D₀
    (Fintype.card (Unit ⊕ (Option (Fin n) × ρ))) w a b₀ n m₀ u power C₀ d₀ t z hC hd ht₀
    hH hM hA hF Z ((e:ℝ)*Real.log p) v), eventual_group_size scale k c (C₀+t),
    eventual_group_window scale 1 c (C₀+t)] with j hj hgroup hwin
  intro R N j₀ M d card bits U₀ δ₀ r H Hf K F J A I S σ _ _ _ _ _ V E _ base
    chart Q label place _ _ hn _ _ _ _ _ _ _ _ _ P _ _ _ fw hdisc hsz g C hN hg hA₀ embed
    loci hbad q hq hc hcg hi hp ht accept arch good ha₀ hw incidence hother l jets ii rad coords
    raw hpresent henvelope src den hden hdim clear δ hδ hheight hraw hrecv hfin W
  let X := (v:ℝ) * Real.log N
  let B := ⌈(m j:ℝ)*R^(C₀+100)⌉₊
  obtain ⟨_,hr,hr₀,hr₁,hh,he,hX,hxa,hv,h₀,h₁,h₂,h₃,hball⟩ := hj (aux j)
  have hR : 1 ≤ R := by change 4 ≤ R at hr; linarith
  have hT : (Fintype.card P : ℝ) ≤ 4*R^62 := by
    have hh₀ : 1 ≤ R^31 := one_le_pow₀ hR
    have hceil : (⌈R^31⌉₊ : ℝ) ≤ 2*R^31 := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ R^31 by linarith)]
    rw [hsz, Nat.cast_pow]
    calc
      _ ≤ (2*R^31)^2 := by gcongr
      _ = 4*R^62 := by ring
  obtain ⟨U,hU,_,hz,hinf,L,hL,hcost,hclear,hwords⟩ := letterAcceptedOptionRate chart Q label p place hn fw R hR hsz hN hg hA₀
    embed loci hbad c q hq hc hcg hi hp ht accept arch good ha₀ hw hother B H hh
    (hball F _ hdisc hT) jets ii bits d rad coords raw hpresent henvelope src den hden
    a b₀ j₀ e m₀ hb₀ clear U₀ δ₀ r M₁ Hf Hf X δ (Real.exp_pos _).le hr₀ hr₁ hM he hX hxa
    hδ (fun l i h => (hheight l i h).trans hv) hraw hrecv hfin
  refine ⟨U,hU,?_,hgroup B h₂ (fun i => Option.elim i 1 raw * U) _ _ _ hT hdim h₀ h₁ h₃ hwords⟩

  have hloc := letterLocalCost bits d a b₀ j₀ n card m₀ U₀ δ₀ r M₁ Hf Hf _ X he hxa
  rw [← mul_assoc ((d:ℝ)+a*j₀) (e:ℝ) (Real.log p)] at hloc
  let Amax := (letterArchCost d j₀ bits n card m₀ U₀ δ₀ r M₁ + ((d:ℝ)+j₀*m₀)*X)/Real.log 2
  let Hbudget := 2 * letterCost bits d a b₀ j₀ n card m₀ U₀ δ₀ r M₁ Hf Hf / Real.log 2
  let recCost := (((d : ℝ) + a * (j₀ : ℝ)) * e * Real.log p + j₀ * Real.log b₀ +
      j₀ * Real.log j₀) / Real.log 2 + bits
  have hrec : 0 ≤ recCost := by
    have lognat (l : ℕ) : 0 ≤ Real.log (l:ℝ) := by
      rcases Nat.eq_zero_or_pos l with hl | hl
      · simp [hl]
      · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ l from hl))
    have hp' := lognat p
    have hb' := lognat b₀
    have hj' := lognat j₀
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    unfold recCost
    positivity
  have hrec' : recCost ≤ Hbudget := by
    unfold Hbudget
    rw [mul_div_assoc]
    change recCost + Amax ≤ _ at hloc
    change 0 ≤ Amax at h₀
    linarith only [hrec,hloc,h₀]
  obtain ⟨hz',hi',hh'⟩ := letterRateWindow (Fintype.card P) c B Amax Hbudget recCost W
    hrec hrec' (by
      unfold W
      rw [Real.rpow_natCast R (C₀+t+130)]
      exact hwin B h₂ _ 1 _ _ hT (by exact one_le_pow₀ (by decide)) h₀ h₁ h₃)
  exact ⟨fun v i j k => (hz v i j k).trans hz', fun τ i j k => (hinf τ i j k).trans hi',
    L,hL,hcost.trans hh',hclear⟩

end Q484.PositiveSection

