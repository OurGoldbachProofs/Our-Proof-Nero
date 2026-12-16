import Q484.PositiveSection.LetterScaledWordsPowerRate
import Q484.PositiveSection.LetterReindex
import Q484.PositiveSection.LetterRates
import Q484.PositiveSection.LetterIncidenceScale
import Q484.Local.OtherAcceptance

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical Fin.CommRing
namespace Q484.PositiveSection
open Q484.Local Q484.Geometry Q484.Readout Q484.Smooth Q484.Division Q484.AddChange NumberField
open Q484.MovingCompare Finset Q484.Scales Filter

theorem letterRates_reindex {K F X Y S : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] {p : ℕ} [Fact p.Prime]
    {place : Ideal (𝓞 K)} [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {W : ℝ} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (idx : Y ≃ X) (U : Matrix X X F) (raw : S → Matrix X X F)
    (hrate : letterRates p place W (fun i : Option S => Option.elim i 1 raw * U)) :
    letterRates p place W (fun i : Option S =>
      Option.elim i 1 (fun s => (raw s).submatrix idx idx) * U.submatrix idx idx) := by
  have he (i : Option S) :
      Option.elim i 1 (fun s => (raw s).submatrix idx idx) * U.submatrix idx idx =
        (Option.elim i 1 raw * U).submatrix idx idx := by
    cases i with
    | some s => exact (letterReindexMul idx (raw s) U).symm
    | none =>
      change 1 * U.submatrix idx idx = (1 * U).submatrix idx idx
      rw [one_mul, one_mul]
  simp_rw [he]
  obtain ⟨hv,ha,J,hJ,hlog,hden⟩ := hrate
  exact ⟨fun v i j k => hv v i (idx j) (idx k), fun τ i j k => ha τ i (idx j) (idx k),
    J,hJ,hlog,fun i j k => hden i (idx j) (idx k)⟩

set_option maxHeartbeats 8800000 in
theorem letterGridWordsPowerRate {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    {ρ : Type} [Fintype ρ] (n D₀ w a b₀ m₀ u power C₀ d₀ g z p e v k c : ℕ)
    [Fact p.Prime] (hC : k+65+1 ≤ C₀) (hd : d₀+2 ≤ C₀) (hb₀ : 0 < b₀)
    {H₀ M₁ A₀ F₀ : ℝ} (hH : 0 ≤ H₀) (hM : 1 ≤ M₁) (hA : 0 ≤ A₀) (hF : 0 ≤ F₀)
    (Z G G₀ : ℝ) (hG : 0 ≤ G) (hG₀ : 0 ≤ G₀) :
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
    let t := 62*(g+1)+4
    ∀ {K F S σ : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} 
    [NeZero N] {base : fieldSource K ⟶ E.total}
    (chart : RegularChart E.total base ρ) (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (hn : ¬p ∣ N)
    [Fintype S]
    {P : Type} [Fintype P] [Nonempty P] [DecidableEq P]
    (fw : complexBallApproximation F) (hdisc : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ Z*(m j:ℝ)^z)
    (hsz : Fintype.card P = ⌈R^31⌉₊^2) {C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hA₀ : Fintype.card (Fin n → ZMod N) = N ^ (2*g))
    (loci : ∀ K : Finset P, (Option (Fin n)) → Finset (↥K → (Fin n → ZMod N)))
    (hbad : ∀ K : Finset P, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (q : ℕ)
    (hq : 0 < q) (hc : c ≤ Fintype.card P) (hcg : Fintype.card (Option (Fin n)) * g ≤ c)
    (hi : 3 * ((Fintype.card P).choose (g+1) * (Fintype.card (Option (Fin n)) * C)) < N^2)
    (hp : 3 * (Fintype.card P * Fintype.card P) < Fintype.card ((Option (Fin n)) → (Fin n → ZMod N)))
    (ht : 3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) * Fintype.card (FullGrid (Fin n) N)) *
      (Fintype.card P).choose c) < q^c)
    (accept : ↥(receivingPlaces F place) → (FullGrid (Fin n) N) → Prop) (arch : (InfinitePlace F) → (FullGrid (Fin n) N) → Prop)
    (ha₀ : ∀ v x, (univ.filter fun a : (Option (Fin n)) → (Fin n → ZMod N) => ¬ accept v (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
      Fintype.card ((Option (Fin n)) → (Fin n → ZMod N)))
    (hw : ∀ w x, (univ.filter fun a : (Option (Fin n)) → (Fin n → ZMod N) => ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
      Fintype.card ((Option (Fin n)) → (Fin n → ZMod N))),
    let incidence := (powersetCard (g+1) (univ : Finset P)).biUnion
      (fun K => incidenceSamples K (productLoci (loci K)))
    ∀ {l : ℕ} (jets : Finset (Fin l → ℕ)) (ii : F) 
      (rad : (FullGrid (Fin n) N) → (F →+* ℂ) → ℝ)
      (coords : (FullGrid (Fin n) N) → (F →+* ℂ) → (Fin l → ℂ) → σ → ℂ)
      (raw : S → Matrix ((FullGrid (Fin n) N) × ↥jets) ((FullGrid (Fin n) N) × ↥jets) F),
    (∀ u, jetPresentation jets (Equiv.refl _) 1 ii bits d rad coords (raw u)) →
    (∀ i, jointEnvelope (K := F) (fun z => ∃ u x y, x.1 = i ∧ raw u x y = z) H) →
    ∀ (den : FullGrid (Fin n) N → Ideal (𝓞 F)),
    (∀ x, maximalRow chart Q label x (den x)) →
    Fintype.card ((FullGrid (Fin n) N) × ↥jets) ≤ 2^auxU k (m j) →
    (∀ u i k r, IdealClears (letterIdeal (den i) bits d a b₀ j₀)
      (raw u (i,k) (i,r))) →
    ∀ (δ : S → ℂ),
    (∀ u, ‖δ u‖ ≤ δ₀) →
    (∀ (l : InfinitePlace F) i, arch l i → rowHeight chart Q label i l.embedding ≤
      (N:ℝ)^v) →
    (∀ u (ψ : F →+* ℂ) i k s, ‖ψ (raw u (i,k) (i,s))‖ ≤
      (((d:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
        (U₀ * Real.exp ‖δ u‖ + 2/(2:ℝ)^bits)) *
        ((rowHeight chart Q label i ψ * 2^n)^d /
        rowGridRadius chart Q label i ψ r M₁ m₀ ^ j₀)) →
    (∀ (v : ↥(receivingPlaces F place)) i, accept v i →
        ∀ (hx : chartKeep chart Q label i) j t,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm v))
          (sectionValue chart.U (chart.coord t) (gridBlock Q label i j).toMul.left
            (hx j))‖ ≤ (p:ℝ)^e) →
    (∀ f ∉ incidence, Function.Injective f →
      ∃ (base₀ : FinitePlace F → ℝ) (cost : FinitePlace F → Option (Fin n) → Finset P → ℝ),
        (∀ y, 0 ≤ base₀ y) ∧ (∀ q, coefficientCost q base₀ (fun _ => 0) ≤ G₀*(1+Real.log N)) ∧
        (∀ y j (S : Finset P), S.card = g+1 → 0 ≤ cost y j S) ∧
        (∀ j (S : Finset P), S.card = g+1 → ∀ q : Finset (FinitePlace F),
          ∑ y ∈ q, cost y j S / Module.finrank ℚ F ≤ G) ∧
        ∀ y ∉ receivingPlaces F place, ∀ (x : FullGrid (Fin n) N) (j : Option (Fin n)) (S : Finset P),
          S.card = g+1 → ∃ i ∈ S,
          let z := x + gridTorsionEmbed (Fin n) N (f i)
          ∀ (h : chartKeep chart Q label z) t,
            y (sectionValue chart.U (chart.coord t) (gridBlock Q label z j).toMul.left (h j)) ≤
              Real.exp (base₀ y + cost y j S)) →
    let W := (m j:ℝ)*R^((C₀+t+130:ℕ):ℝ)
    ∃ U : Matrix ((FullGrid (Fin n) N) × ↥jets) ((FullGrid (Fin n) N) × ↥jets) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card ((FullGrid (Fin n) N) × ↥jets) : ℝ) * (2 * (c:ℝ)) ∧
      letterRates p place W (fun i : Option S => Option.elim i 1 raw * U) ∧
      ∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List (Option S)),
        (∀ t' y, (digits t' y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => Option.elim i 1 raw * U) digits W ((2:ℝ)^W)) := by
  filter_upwards [letterScaledWordsPowerRate (ρ := ρ) scale n D₀ w a b₀ m₀ u power C₀ d₀
    (62*(g+1)+4) z p e v k c hC hd (by omega) hb₀ hH hM hA hF Z,
    scale.m_top.eventually (letterIncidenceScale g power (Fintype.card (Option (Fin n))) G₀ G hG₀ hG),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j hj hu hr
  intro R N j₀ M d card bits U₀ δ₀ r H t K F S σ _ _ _ _ _ V E _ base
    chart Q label place _ _ hn _ P _ _ _ fw hdisc hsz C hN hg hA₀ loci hbad q hq hc hcg
    hi hp ht accept arch ha₀ hw incidence l jets ii rad coords raw hpresent henvelope den hden
    hdim clear δ hδ hheight hraw hrecv cert
  have hT : (Fintype.card P : ℝ) ≤ 4*R^62 := by
    have hh₀ : 1 ≤ R^31 := one_le_pow₀ hr
    have hceil : (⌈R^31⌉₊ : ℝ) ≤ 2*R^31 := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ R^31 by linarith)]
    rw [hsz, Nat.cast_pow]
    calc
      _ ≤ (2*R^31)^2 := by gcongr
      _ = 4*R^62 := by ring
  obtain ⟨good,hother,hfin⟩ := otherAcceptance chart Q label (receivingPlaces F place) g
    incidence (G₀*(1+Real.log N)) G (R^t) (hu _ hT) cert
  obtain ⟨U,hU,hrate,hwrd⟩ := hj chart Q label place hn fw hdisc hsz hN hg hA₀ (gridTorsionEmbed (Fin n) N)
    loci hbad q hq hc hcg hi hp ht accept arch good ha₀ hw hother jets ii rad coords raw hpresent
    henvelope id den hden hdim clear δ hδ hheight hraw hrecv hfin
  intro W
  have he : (fun a b : FullGrid (Fin n) N × ↥jets => Classical.propDecidable (a = b)) =
        (fun a b : FullGrid (Fin n) N × ↥jets => instDecidableEqProd a b) := Subsingleton.elim _ _
  refine ⟨U,?_,?_,?_⟩
  · rw [he]
    exact hU
  · rw [he]
    exact hrate
  · intro n' l' x digits hlen
    rw [he]
    exact hwrd x digits hlen

end Q484.PositiveSection



