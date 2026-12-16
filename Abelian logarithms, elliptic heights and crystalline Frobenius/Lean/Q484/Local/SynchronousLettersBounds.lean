import Q484.Local.ScalarLetterCostsBounds
import Q484.MovingCompare.CorrectionBudget
import Q484.Local.SynchronousGroups
namespace Q484.MovingCompare
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical

set_option maxHeartbeats 4200000 in
theorem synchronous_letters_bounds {F I D S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I] [Nonempty I]
    (fw : complexBallApproximation F)
    (sample : Finset I) (hs : sample.Nonempty) (p B c : ℕ) (hp : p^2 ≤ sample.card)
    (R : ℝ) (hr : 0 ≤ R) (hp' : R^31 ≤ (p:ℝ))
    (bad : FinitePlace F → Finset I) (bad' : InfinitePlace F → Finset I)
    (hf : ∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (ha : ∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (H : ℝ) (hh : 0 ≤ H) (hb : ballThreshold F + sample.card * H ≤ B * Real.log 2)
    (raw : S → Matrix (I × D) (I × D) F)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k r, raw u (i,k) (i,r) = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (block : ∀ u (i j : I × D), i.1 ≠ j.1 → raw u i j = 0)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k r,
      l (raw u (i,k) (i,r)) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k r,
      ‖l.embedding (raw u (i,k) (i,r))‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax) :
    let T := sample.card
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix (I × D) (I × D) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (I × D) : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z) height ∧
      (∀ (w : FinitePlace F) i j k, w ((raw i * U) j k) ≤
        max (w ((2 : F)^B))⁻¹ ((2:ℝ)^b w * (w ((T.factorial : F)^c))⁻¹)) ∧
      (∀ (w : InfinitePlace F) i j k, ‖w.embedding ((raw i * U) j k)‖ ≤
        (2:ℝ)^aa w + c * (((T:ℝ)+1)^c * ((2:ℝ)^aa w * ((T:ℝ)+1)^c + 1))) ∧
      ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ normalizedLogNorm J ≤ height ∧
      (∀ i j k, IdealClears J ((raw i * U) j k)) ∧
      ∀ {n l length : ℕ} {x budget bound : ℝ} (digits : Fin (n*l) × Bool → ℤ → List S),
        (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t u).length ≤ length) →
        ((Fintype.card (I × D) : ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^length ≤ bound →
        (length : ℝ) * height ≤ budget * Real.log 2 →
        Nonempty (WordSize (n := n) (l := l) x (fun i => raw i * U) digits budget bound) := by
  intro T height
  obtain ⟨rem,blocks,e,_,hsize,hwidth,E,E',he,he',_,hi,hi'⟩ :=
    synchronousGroups sample hs p c hp bad bad' hf ha
  have result := scalar_letter_costs_bounds fw (greedyWidth rem blocks) T B c hwidth E E' H hh he hb
    (gridBlockIndex e D) (fun u => gridBlockRestrict e (raw u))
    (fun g i => hrow (e.symm ⟨g,i⟩)) b aa he'
    (fun g u i j hij => block u (e.symm ⟨g,i.1⟩,i.2) (e.symm ⟨g,j.1⟩,j.2) (fun h => hij (by
      have eq : (⟨g,i.1⟩ : Σ g, Fin (greedyWidth rem blocks g)) = ⟨g,j.1⟩ := e.symm.injective h
      simpa using eq)))
    (fun g l u i hn => reg l u (e.symm ⟨g,i⟩) (fun h => hn ((hi g l i).mpr h)))
    (fun g l u i hn => reg' l u (e.symm ⟨g,i⟩) (fun h => hn ((hi' g l i).mpr h)))
    A Hbudget hA hcst hb₀ haa hbudget aMax hmax
  rw [synchronousGrid e raw block] at result
  obtain ⟨U,hU,env,hfin,hinf,J,hJ,cost,clear,words⟩ := result
  refine ⟨U,?_,env,hfin,hinf,J,hJ,cost,clear,words⟩
  rw [Fintype.card_prod]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hU) (pow_nonneg hr 31)).trans
    (correction_budget (G := ↥blocks ⊕ ↥rem) (D := D) (c := c) R hp' (by simpa using hsize))

end Q484.MovingCompare

