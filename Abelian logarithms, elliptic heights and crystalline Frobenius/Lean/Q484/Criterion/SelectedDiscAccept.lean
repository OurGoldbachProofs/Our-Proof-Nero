import Q484.PositiveSection.ZeroSelectedFactorsAccept
import Q484.Criterion.FactorDenominator
import Q484.Criterion.DiscTransferError
import Q484.Criterion.GreedyEvaluatedFactors
import Q484.Criterion.FactorGlobalBounds
import Q484.Criterion.FactorRate
import Q484.Local.DiscMatrixTransfer
import Q484.Local.ReceivingProduct
import Q484.Division.ReceiveFW

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Criterion
open Q484.PositiveSection Q484.Tensor
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

open Q484.Smooth Q484.Arch

theorem selectedDiscAccept {K F : Type} [Field K] [NumberField K]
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
    (hA : 0 ≤ H)
    (hp : ∀ (ψ : F →+* ℂ) j m, ‖ψ ((P j).coeff m)‖ ≤ Real.exp H)
    (budget : H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
      ((Fintype.card T).choose (g+1) : ℝ) * G ≤ B - Real.log N)
    {D U V : Type} {l : ℕ} (order : ℕ)
    [Fintype D] [Nonempty D] [DecidableEq D] [Fintype U] [Fintype V]
    (idx : D × FullGrid (Fin n) N ≃ FullGrid (Fin n) N × ↥(jetIndices l order))
    (hidx : ∀ k i, (idx (k,i)).1 = i)
    (jet : U → FullGrid (Fin n) N → (Fin l → ℕ) → MvPolynomial V F)
    (he : ∀ x z, (∃ u j m, (jet u x j).coeff m = z) → z = 0 ∨
      ∃ j, MvPolynomial.eval (zeroTupleCoord C label x) (P j) = z)
    (degree : ℕ) (hdeg : ∀ u x j, (jet u x j).totalDegree ≤ degree)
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
          v.val ((jet u x j).coeff m) ≤ Real.exp (receivingCost p Hrecv v.val))
    (fw : fullBallApproximation F)
    (n₀ bits : ℕ) (hn : n₀^2 ≤ Fintype.card T)
    (hb : ballThreshold F + Fintype.card T *
      (H + (Hpoint + Real.log N)*d + Real.log (((d:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × J)))) ≤ bits * Real.log 2)
    (cost : ℝ) (hcost : 0 ≤ cost)
    (hcst : 1 + c * (((Fintype.card T:ℝ)+1)^c * (((Fintype.card T:ℝ)+1)^c + 1)) ≤ (2:ℝ)^cost)
    (Φ : Ideal (𝓞 F) → Equiv.Perm (FullGrid (Fin n) N))
    (x : ∀ w, V → receiveField F p place w)
    (Z : U → Matrix (D × FullGrid (Fin n) N) (D × FullGrid (Fin n) N) F)
    (val : ∀ w, U → FullGrid (Fin n) N → (Fin l → ℕ) → receiveField F p place w)
    (keep : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop) [∀ w, DecidablePred (keep w)]
    (M prec L X : ℝ) (hs : (2:ℝ)^(-40*prec) ≤ M) (hL : 0 ≤ L) (hm : M ≤ (2:ℝ)^L)
    (hx : ∀ w i, ‖x w i‖ ≤ X)
    (hz : ∀ w u i j, ‖algebraMap F (receiveField F p place w) (Z u i j)‖ ≤ M)
    (hbound : max 1 (max ((2:ℝ)^bits)
      ((2:ℝ)^(Hrecv / Real.log 2) * ((Fintype.card T).factorial:ℝ)^c)) *
      (max 1 X)^degree ≤ (2:ℝ)^L)
    (hclose : ∀ w u y, keep w (Φ w.val y) → ∀ j, (∑ t, j t) ≤ order →
      ‖MvPolynomial.eval (x w) (MvPolynomial.map (algebraMap F (receiveField F p place w))
        (jet u (Φ w.val y) j)) - val w u y j‖ ≤ (2:ℝ)^(-40*prec))
    :
    let G := FullGrid (Fin n) N
    let W := primesOverFinset place (𝓞 F)
    let raw := fun u => shiftedJet (jetIndices l order) idx 1 (jet u)
    let π := fun v => shiftPerm (jetIndices l order) idx (Φ v)
    let σ := fun w => algebraMap F (receiveField F p place w)
    let original := fun (w : ↥W) u => shiftedJet (jetIndices l order) idx
      ((Φ w.val).trans ((1 : Equiv.Perm G).trans (Φ w.val).symm))
      (fun y j => if keep w (Φ w.val y) then val w u y j else
        MvPolynomial.eval (x w) (MvPolynomial.map (σ w) (jet u (Φ w.val y) j)))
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
    let out : ↥W → U → Matrix (D × G) (D × G) (MvPolynomial V F) := fun (w : ↥W) u =>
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
          ((degree:ℝ)+1)^Fintype.card V * maxCoeff) ∧
    ∀ (w : ↥W) u, ((lift w.val u).map (σ w)).rank ≤
      ((Z u).map (σ w) - original w u).rank + (1 - corr).rank ∧
      ∀ i j, localPair M ((2:ℝ)^(-40*prec)) (σ w (Z u i j))
        (MvPolynomial.eval (x w) (MvPolynomial.map (σ w) (out w u i j))) := by
  intro G W raw π σ original logSize aMax hTotal e m C₀ heightBound Y maxCoeff
  obtain ⟨S,good,arch,b,aa,hS,hcard,hf,ha,hrow,block,reg,reg',hd',hb',haa,hbudget,hmax,hrate⟩ :=
    zeroSelectedFactorsAccept C Q label place p sel hsize hg hTor hcg P d H B hd hc hA hp budget
      order idx hidx jet he degree hdeg Hpoint Hrecv hH hpoint (receivingCost p Hrecv)
      (receivingCost_nonneg p hrecv) (receivingCost_sum p hrecv) q₁ accept₁ hq₁ ht₁ ha₁ receive
  have hh : 0 ≤ H + (Hpoint + Real.log N)*d + logSize := by
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast NeZero.pos N)
    have hlog' : 0 ≤ logSize := Real.log_nonneg (one_le_pow₀ (by simp))
    positivity
  have pair (w : ↥W) (u : U) := discTransferError (J := order) (jetIndices l order)
    (fun j hj => ((mem_jetIndices _ _ _).mp hj).le) idx (Φ w.val) 1 (σ w) (x w) (jet u)
    (val w u) (keep w) (by positivity : 0 ≤ (2:ℝ)^(-40*prec))
    (hclose w u)
  obtain ⟨corr,lift,hrank,henv,hdegree,hinf,hpair⟩ :=
    greedyEvaluatedFactors fw W (receiveField F p place) (vPrime (NeZero.ne place))
      (receive_compatible F p place) (receive_ultra F p place) p S hS n₀ bits c (by rw [hcard]; exact hn)
      _ hh (by rw [hcard]; exact hb) raw b aa hrow block good arch hf ha reg reg' hb'
      cost hTotal hcost (by rw [hcard]; exact hcst) haa hbudget degree hd' π x Z original M prec L
      hs hL hm (receive_dense F p place) hz pair (by
        intro corr₁ hfin v
        refine receivingProductScaled (receive_ultra F p place v) (σ v)
          (FinitePlace.mk (vPrime (NeZero.ne place) v)) _ (receive_scale_pos F p place v)
          (receive_scale F p place v) (π v.val) raw corr₁ (x v) X (hx v) degree hd'
          bits S.card c b L hfin ?_
        have hv : FinitePlace.mk (vPrime (NeZero.ne place) v) ∈ receivingPlaces F place :=
          ((receivingIndex F place) v).property
        rw [hrate _ hv, factorRate F p place v Hrecv, hcard]
        exact factorDenominatorBound p (σ v) bits (Fintype.card T) c degree Hrecv X L hbound)
  rw [hcard] at henv hinf
  refine ⟨corr,lift,?_⟩
  intro out
  refine ⟨hrank,henv,hdegree,?_,?_,hpair⟩
  · intro w v u i j d₁
    have hs₁ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (hmax w)
    have hY : 0 ≤ Y := by unfold Y; positivity
    exact (hinf w v u i j d₁).trans (add_le_add (add_le_add hs₁ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hs₁ hY) le_rfl) hY)
      (by positivity))) le_rfl)
  exact factorGlobalBounds out heightBound degree aa c Y Y (Fintype.card (D × G) * C₀)
    aMax henv hdegree hinf (by unfold Y; positivity) (by unfold Y; positivity) hmax

end Q484.Criterion
