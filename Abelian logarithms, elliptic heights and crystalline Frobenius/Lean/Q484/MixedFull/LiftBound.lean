import Q484.Local.BoundedReplacement
import Q484.Local.FullBall
import Q484.Local.FamilyEnvelope

namespace Q484.Mixed
open Q484.Local Q484.Smooth IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 1800000

theorem liftBound {F I S : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
    [Nonempty I] (p : ℕ) [hp : Fact p.Prime] (K : S → Type)
    [∀ s, NormedField (K s)] [∀ s, IsUltrametricDist (K s)]
    [∀ s, Algebra F (K s)] [∀ s, NormedAlgebra ℚ_[p] (K s)]
    (prime : S → HeightOneSpectrum (𝓞 F))
    (compat : ∀ s a, ‖algebraMap F (K s) a‖ ≤ 1 → (prime s).valuation F a ≤ 1)
    (dense : ∀ s, DenseRange (algebraMap F (K s))) (fw : complexBallApproximation F)
    (H P : ℝ) (hH : 0 ≤ H) (E : ∀ s, Matrix I I (K s))
    (hE : ∀ s i j, ‖E s i j‖ ≤ (2:ℝ)^H) :
    let L := Real.log p / Real.log 2
    let e := ⌈H / L⌉₊
    let m := 2 * e + ⌈40 * P / L⌉₊ + 1
    ∃ lift : S → Matrix I I F,
      (∀ s, ((lift s).map (algebraMap F (K s))).rank ≤ (E s).rank) ∧
      (∀ s i j, ‖(E s - (lift s).map (algebraMap F (K s))) i j‖ ≤ (2:ℝ)^(-40 * P)) ∧
      (∀ s i j (σ : F →+* ℂ), ‖σ (lift s i j)‖ ≤ (Fintype.card I : ℝ) *
          (Real.exp (ballThreshold F) * (p:ℝ)^m / (p:ℝ)^e)^2) ∧
      jointEnvelope (K := F) (fun x => ∃ s i j, lift s i j = x)
        (2 * (e:ℝ) * Real.log p + Real.log (max 1 ((Fintype.card I : ℝ) *
          (Real.exp (ballThreshold F) * (p:ℝ)^m / (p:ℝ)^e)^2))) := by
  intro L e m
  have fact (s : S) : ∃ (c : Fin (E s).rank → I) (B : Matrix (Fin (E s).rank) I (K s)),
      E s = (E s).submatrix id c * B ∧ ∀ i j, ‖B i j‖ ≤ 1 := by
    obtain ⟨r,c,hd⟩ := exists_rank_minor (E s)
    exact maximumMinorFactorization (E s) (by simp) r c hd
  choose c B hb using fact
  have ultra (s : S) (x y : K s) := IsUltrametricDist.norm_add_le_max x y
  obtain ⟨lift,denom,arch,err⟩ := normalized_joint_lift (K := F)
    (fun s => Fin (E s).rank) K ultra p H P (ballThreshold F)
    (fun s => ballWeight p (prime s)) (fun s => ballWeight_le_one p (prime s))
    prime compat E (fun s => (E s).submatrix id (c s)) B (fun s => (hb s).1)
    (fun s => by simp) (fun s i j => hE s i (c s j))
    (fun s i j => ((hb s).2 i j).trans (Real.one_le_rpow (by norm_num) hH))
    (ballPlaces K p m prime compat dense ultra fw.real.finite)
  refine ⟨lift,fun s => (err s).1,fun s => (err s).2,?_,?_⟩
  · intro s i j σ
    refine (arch s i j σ).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [Fintype.card_fin]
    exact Nat.cast_le.mpr (E s).rank_le_card_width
  refine family_lift_envelope p e hp.out.pos lift (Ideal.span {(↑(p ^ (2*e)) : 𝓞 F)})
    rfl ?_ E (Real.exp (ballThreshold F) * (p:ℝ)^m / (p:ℝ)^e) ?_
  · intro s i j
    apply idealClears_natCast
    rw [Nat.cast_pow]
    exact denom s i j
  · intro s i j σ
    simpa only [Fintype.card_fin] using arch s i j σ

end Q484.Mixed
