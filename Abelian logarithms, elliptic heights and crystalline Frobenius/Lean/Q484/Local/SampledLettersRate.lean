import Q484.Local.SynchronousLettersBounds
import Q484.Local.CorrectedReceive
import Q484.Local.SynchronousSample
namespace Q484.MovingCompare
open Q484.Division IsDedekindDomain Q484.Local Q484.Smooth NumberField Finset
open scoped NumberField Classical

set_option maxHeartbeats 6000000 in
theorem sampled_letters_rate {Base : Type} [Field Base] [NumberField Base] {F J A I D S : Type} [Field F] [NumberField F] [Algebra Base F]
    [Fintype S] [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    [AddCommGroup A] [Fintype A] [DecidableEq A] [AddCommGroup I] [Fintype I] [DecidableEq I]
    {P : Type} [Fintype P] [Nonempty P] [DecidableEq P]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F) (R : ℝ) (hr : 1 ≤ R)
    (hsz : Fintype.card P = ⌈R^31⌉₊^2) {N g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hA₀ : Fintype.card A = N ^ (2*g)) (embed : (J → A) ↪ I)
    (loci : ∀ K : Finset P, J → Finset (↥K → A))
    (hbad : ∀ K : Finset P, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (recv : Finset (FinitePlace F)) (c q : ℕ)
    (hq : 0 < q) (hc : c ≤ Fintype.card P) (hcg : Fintype.card J * g ≤ c)
    (hi : 3 * ((Fintype.card P).choose (g+1) * (Fintype.card J * C)) < N^2)
    (hp : 3 * (Fintype.card P * Fintype.card P) < Fintype.card (J → A))
    (ht : 3 * (((recv.card + Fintype.card (InfinitePlace F)) * Fintype.card I) *
      (Fintype.card P).choose c) < q^c)
    (accept : ↥recv → I → Prop) (arch : (InfinitePlace F) → I → Prop)
    (good : (P → J → A) → (FinitePlace F) → I → Prop)
    (ha₀ : ∀ v x, (univ.filter fun a : J → A => ¬ accept v (x + embed a)).card * q ≤
      Fintype.card (J → A))
    (hw : ∀ w x, (univ.filter fun a : J → A => ¬ arch w (x + embed a)).card * q ≤
      Fintype.card (J → A)) :
    let incidence := (powersetCard (g+1) (univ : Finset P)).biUnion
      (fun K => incidenceSamples K (productLoci (loci K)))
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥recv) x, accept v x → good f v.val x) →
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ recv, ∀ x,
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ Fintype.card J * g) →
    ∀ (B : ℕ) (H : ℝ), 0 ≤ H → ballThreshold F + Fintype.card P * H ≤ B * Real.log 2 →
    ∀ (raw : S → Matrix (I × D) (I × D) F),
    (∀ i, jointEnvelope (K := F) (fun z => ∃ u k r, raw u (i,k) (i,r) = z) H) →
    (∀ u (i j : I × D), i.1 ≠ j.1 → raw u i j = 0) →
    ∀ (aa : InfinitePlace F → ℝ) (aMax extra Hbudget : ℝ),
    (∀ l, 0 ≤ aa l) → (∀ l, aa l ≤ aMax) → 0 ≤ extra →
    (1 + c * (((Fintype.card P : ℝ)+1)^c * (((Fintype.card P : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ extra) →
    (∀ (l : InfinitePlace F) u i, arch l i → ∀ k r,
      ‖l.embedding (raw u (i,k) (i,r))‖ ≤ (2 : ℝ) ^ aa l) →
    (∀ f ∉ incidence, Function.Injective f →
      ∃ b : FinitePlace F → ℝ,
      (∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) =
        receivingCost p recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
      (∀ w, 0 ≤ b w) ∧ (∀ s, coefficientCost s b aa ≤ Hbudget) ∧
      ∀ (l : FinitePlace F) u i, good f l i → ∀ k r, l (raw u (i,k) (i,r)) ≤ (2 : ℝ)^b l) →
    let T := Fintype.card P
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + extra) * Real.log 2
    ∃ U : Matrix (I × D) (I × D) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (I × D) : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z) height ∧
      (∀ v i j k, ‖algebraMap F (receiveField F p place v) ((raw i * U) j k)‖ ≤
        max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (T.factorial : ℝ)^c)) ∧
      (∀ (τ : F →+* ℂ) i j k, ‖τ ((raw i * U) j k)‖ ≤
        (2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) ∧
      ∃ den : Ideal (𝓞 F), den ≠ ⊥ ∧ normalizedLogNorm den ≤ height ∧
      (∀ i j k, IdealClears den ((raw i * U) j k)) ∧
      ∀ {n l length : ℕ} {x budget bound : ℝ} (digits : Fin (n*l) × Bool → ℤ → List S),
        (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t u).length ≤ length) →
        ((Fintype.card (I × D) : ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^length ≤ bound →
        (length : ℝ) * height ≤ budget * Real.log 2 →
        Nonempty (WordSize (n := n) (l := l) x (fun i => raw i * U) digits budget bound) := by
  intro incidence hrecv hother B H hh hb raw hrow block aa aMax extra Hbudget haa hmax hA hcst harch hfin
  obtain ⟨f,sample,hfi,hinj,_,hs,hcard,hf,ha⟩ := synchronousSample hN hg hA₀ embed loci hbad
    recv c q hq hc hcg hi hp ht accept arch good ha₀ hw hrecv hother
  obtain ⟨b,hrate,hb₀,hbudget,reg⟩ := hfin f hfi hinj
  have h := synchronous_letters_bounds fw sample hs ⌈R^31⌉₊ B c (by rw [hcard,hsz]) R
    (zero_le_one.trans hr) (Nat.le_ceil _) _ _ hf ha H hh (by rw [hcard]; exact hb)
    raw hrow b aa block
    (fun l u i hi => reg l u i (by simpa using hi))
    (fun l u i hi => harch l u i (by simpa using hi))
    extra Hbudget hA (by rw [hcard]; exact hcst) hb₀ haa hbudget aMax hmax
  rw [hcard] at h
  obtain ⟨U,hU,henv,hfinite,hinfinite,tail⟩ := h
  refine ⟨U,hU,henv,?_,?_,tail⟩
  · intro v i j k
    exact correctedReceive p place v _ B (Fintype.card P) c b recvHeight
      (hrate v).le (fun w => hfinite w i j k)
  · intro τ i j k
    have hh' := hinfinite (InfinitePlace.mk τ) i j k
    rw [InfinitePlace.norm_embedding_eq] at hh'
    have ha' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (hmax (InfinitePlace.mk τ))
    refine hh'.trans ?_
    gcongr

end Q484.MovingCompare

