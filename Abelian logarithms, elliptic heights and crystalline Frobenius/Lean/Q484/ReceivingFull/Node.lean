import Q484.ReceivingFull.Alphabet
import Q484.ReceivingFull.BadBudget
import Q484.ReceivingFull.Perm
import Q484.ReceivingFull.Shift

namespace Q484.ReceivingFull
open Q484.Criterion Q484.Smooth Q484.General Q484.Local Q484.Tensor Q484.Division
open NumberField IsDedekindDomain MvPolynomial
open scoped Classical
set_option maxHeartbeats 1000000

theorem node_bounds {K F T J I V : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {k : ℕ} (m : ℕ)
    (raw : BoundedAlphabet (T × J) k m → Matrix I I (MvPolynomial V F))
    (π : Ideal (𝓞 F) → Equiv.Perm I) (corr : Matrix I I F)
    (x : ∀ w, V → receiveField F p place w)
    (bad degree : ℕ) (A H budget size prec : ℝ)
    (hdeg : (degree:ℝ) ≤ budget) (ha : A ≤ Real.exp budget) (hh : H ≤ budget) :
    let W := primesOverFinset place (𝓞 F)
    let Ξ := (T × ((Fin k → ℤ) ⊕ Finset (Fin k))) × J
    ∀ (Z : Ξ → Matrix I I F) (lift : Ideal (𝓞 F) → Ξ → Matrix I I F),
    let out := fun v r => waveShear (π v) (raw (boundedPick m r)) *
      (waveShear (π v) corr).map (C : F →+* MvPolynomial V F) +
      (lift v r).map (C : F →+* MvPolynomial V F)
    (∀ v ∈ W, ∀ r, (lift v r).rank ≤ bad + (1-corr).rank) →
    jointEnvelope (fun z => ∃ v : ↥W, ∃ r i j e, (out v.val r i j).coeff e = z) H →
    (∀ v ∈ W, ∀ r i j, (out v r i j).totalDegree ≤ degree) →
    (∀ (τ : InfinitePlace F), ∀ v ∈ W, ∀ r i j e, ‖τ.embedding ((out v r i j).coeff e)‖ ≤ A) →
    (∀ w : ↥W, let ρ := algebraMap F (receiveField F p place w)
      ∀ t a, boundedLetter m a → a.isLeft = true → ∀ r i j,
      localPair ((2:ℝ)^size) ((2:ℝ)^(-40*(2*prec))) (ρ (Z ((t,a),r) i j))
        (eval (x w) (MvPolynomial.map ρ (out w.val ((t,a),r) i j)))) →
    let L := boundedLift m (fun v (u : BoundedAlphabet (T × J) k m) =>
      lift v ((u.1.1,u.2.val),u.1.2))
    let shift := fun v r => waveShear (π v) (boundedExtension m (fun _ : Unit => raw) () r) *
      (waveShear (π v) corr).map (C : F →+* MvPolynomial V F) +
      (L v r).map (C : F →+* MvPolynomial V F)
    (∀ v ∈ W, ∀ r, (L v r).rank ≤ bad + (1-corr).rank) ∧
    (∀ v ∈ W, ∀ r i j, ((shift v r i j).totalDegree:ℝ) ≤ budget) ∧
    (∀ (τ : InfinitePlace F), ∀ v ∈ W, ∀ r i j e, ‖τ.embedding ((shift v r i j).coeff e)‖ ≤ Real.exp budget) ∧
    jointEnvelope (fun z => ∃ v : ↥W, ∃ r i j e, (shift v.val r i j).coeff e = z) budget ∧
    ∀ w : ↥W, let ρ := algebraMap F (receiveField F p place w)
      ∀ t a, boundedLetter m a → a.isLeft = true → ∀ r i j,
      localPair ((2:ℝ)^size) ((2:ℝ)^(-40*(2*prec))) (ρ (Z ((t,a),r) i j))
        (eval (x w) (MvPolynomial.map ρ (shift w.val ((t,a),r) i j))) := by
  intro W Ξ Z lift out hl he hd hi hp L shift
  have eq (v : Ideal (𝓞 F)) (r : Ξ) (hr : boundedLetter m r.1.2) :
      shift v r = out v r := by
    rcases r with ⟨⟨t,a⟩,j⟩
    change boundedLetter m a at hr
    simp only [shift,L,boundedExtension,boundedLift,out,boundedPick,hr,dite_eq_left]
  have hz (v : Ideal (𝓞 F)) (r : Ξ) (hr : ¬ boundedLetter m r.1.2) :
      shift v r = 0 := by
    have hzero : waveShear (π v) (0 : Matrix I I (MvPolynomial V F)) = 0 := rfl
    unfold shift L boundedExtension boundedLift
    split
    · exact False.elim (hr (by assumption))
    · rw [hzero,zero_mul,zero_add]
      ext i j
      simp
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v hv r
    unfold L boundedLift
    split
    · exact hl v hv _
    · simp
  · intro v hv r i j
    by_cases hr : boundedLetter m r.1.2
    · rw [eq v r hr]
      exact (Nat.cast_le.mpr (hd v hv r i j)).trans hdeg
    · rw [hz v r hr]
      simpa using (le_trans (Nat.cast_nonneg degree) hdeg)
  · intro τ v hv r i j e
    by_cases hr : boundedLetter m r.1.2
    · rw [eq v r hr]
      exact (hi τ v hv r i j e).trans ha
    · rw [hz v r hr]
      simpa using (Real.exp_pos budget).le
  · obtain ⟨f,g,hf,hg,hfin,hinf,hcost⟩ := he
    refine ⟨f,g,hf,hg,?_,?_,fun s => (hcost s).trans hh⟩
    · rintro v _ ⟨w,r,i,j,e,rfl⟩
      by_cases hr : boundedLetter m r.1.2
      · rw [eq w.val r hr]
        exact hfin v _ ⟨w,r,i,j,e,rfl⟩
      · rw [hz w.val r hr]
        simpa using (Real.exp_pos (f v)).le
    · rintro v _ ⟨w,r,i,j,e,rfl⟩
      by_cases hr : boundedLetter m r.1.2
      · rw [eq w.val r hr]
        exact hinf v _ ⟨w,r,i,j,e,rfl⟩
      · rw [hz w.val r hr]
        simpa using (Real.exp_pos (g v)).le
  · intro w ρ t a h₁ h₂ r i j
    rw [eq w.val ((t,a),r) h₁]
    exact hp w t a h₁ h₂ r i j

#print axioms node_bounds
end Q484.ReceivingFull

