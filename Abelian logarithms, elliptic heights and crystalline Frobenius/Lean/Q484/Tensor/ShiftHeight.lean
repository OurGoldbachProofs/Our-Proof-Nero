import Q484.Tensor.ShiftReplacement
import Q484.Local.HeightReplacement

namespace Q484.Tensor
open Q484.Local Q484.Smooth MvPolynomial NumberField
open scoped NumberField
variable {K I T : Type*} [Field K] [NumberField K] [Fintype I]

theorem shiftFamilyEnvelope {A : Type*}
    (P : A → Matrix I I (MvPolynomial T K)) (U L : A → Matrix I I K)
    (H G R : ℝ)
    (hP : jointEnvelope (K := K) (fun x => ∃ z i j d, (P z i j).coeff d = x) H)
    (hU : jointEnvelope (K := K) (fun x => ∃ z i j, U z i j = x) G)
    (hL : jointEnvelope (K := K) (fun x => ∃ z i j, L z i j = x) R) :
    jointEnvelope (K := K) (fun x => ∃ z i j d, ((P z * (U z).map (C : K →+* MvPolynomial T K) + (L z).map (C : K →+* MvPolynomial T K) : Matrix I I (MvPolynomial T K)) i j).coeff d = x)
      (H + G + R + Real.log ((Fintype.card I : ℝ) + 1)) := by
  obtain ⟨p,a,hp,ha,pf,pa,pc⟩ := hP
  obtain ⟨u,b,hu,hb,uf,ua,uc⟩ := hU
  obtain ⟨l,c,hl,hc,lf,la,lc⟩ := hL
  refine ⟨fun v => p v + u v + l v,
    fun v => a v + b v + c v + Real.log ((Fintype.card I : ℝ) + 1),
    fun v => add_nonneg (add_nonneg (hp v) (hu v)) (hl v),
    fun v => add_nonneg (add_nonneg (add_nonneg (ha v) (hb v)) (hc v))
      (Real.log_nonneg (by simp)), ?_, ?_, ?_⟩
  · rintro v _ ⟨z,i,j,d,rfl⟩
    exact corrected_coeff_finite v (P z) (U z) (L z) (hp v) (hu v) (hl v)
      (fun i j d => pf v _ ⟨z,i,j,d,rfl⟩) (fun i j => uf v _ ⟨z,i,j,rfl⟩)
      (fun i j => lf v _ ⟨z,i,j,rfl⟩) i j d
  · rintro v _ ⟨z,i,j,d,rfl⟩
    exact corrected_coeff_arch v.embedding (P z) (U z) (L z) (ha v) (hb v) (hc v)
      (fun i j d => pa v _ ⟨z,i,j,d,rfl⟩) (fun i j => ua v _ ⟨z,i,j,rfl⟩)
      (fun i j => la v _ ⟨z,i,j,rfl⟩) i j d
  · intro s
    rw [coefficientCost_output]
    exact add_le_add (add_le_add (add_le_add (pc s) (uc s)) (lc s)) le_rfl

/-- Applied to A = selected places × shift letters. All coefficients
use the same local bounds, including those of the principal lift. -/
theorem shiftReplacementHeight {A : Type*}
    (p e : ℕ) (hp : 0 < p)
    (P : A → Matrix I I (MvPolynomial T K)) (U L : A → Matrix I I K)
    (D : Ideal (𝓞 K)) (hd : D = Ideal.span {(↑(p ^ (2 * e)) : 𝓞 K)})
    (clear : ∀ z i j, IdealClears D (L z i j))
    (B : ℝ) (arch : ∀ z i j (σ : K →+* ℂ), ‖σ (L z i j)‖ ≤ B)
    (H G : ℝ)
    (hP : jointEnvelope (K := K) (fun x => ∃ z i j d, (P z i j).coeff d = x) H)
    (hU : jointEnvelope (K := K) (fun x => ∃ z i j, U z i j = x) G) :
    jointEnvelope (K := K) (fun x => ∃ z i j d,
      ((P z * (U z).map C + (L z).map C : Matrix I I (MvPolynomial T K)) i j).coeff d = x)
      (H + G + (2 * (e : ℝ) * Real.log p + Real.log (max 1 B)) +
        Real.log ((Fintype.card I : ℝ) + 1)) :=
  shiftFamilyEnvelope P U L H G _ hP hU (lift_joint_envelope p e hp L D hd clear B arch)

open IsDedekindDomain
set_option maxHeartbeats 1600000 in
theorem shiftHeight {F I V Shift : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (s : Finset (Ideal (𝓞 F))) (K : ↥s → Type) [∀ v, NormedField (K v)]
    [∀ v, Algebra F (K v)]
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (K v)] (H P disc : ℝ)
    (w : ↥s → ℝ) (hw : ∀ v, w v ≤ 1)
    (prime : ↥s → HeightOneSpectrum (𝓞 F))
    (compatible : ∀ v (a : F), ‖algebraMap F (K v) a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (Ashift : Shift → Matrix I I F)
    (shift : Ideal (𝓞 F) → Shift → Matrix I I (MvPolynomial V F))
    (correction : Ideal (𝓞 F) → Shift → Matrix I I F)
    (Hraw HU : ℝ)
    (hraw : jointEnvelope (K := F) (fun z => ∃ v : ↥s, ∃ u i j d, (shift v.val u i j).coeff d = z) Hraw)
    (hU : jointEnvelope (K := F) (fun z => ∃ v : ↥s, ∃ u i j, correction v.val u i j = z) HU)
    (original : ∀ v, Shift → Matrix I I (K v)) (x : ∀ v, V → K v)
    (size : ℝ) (hs : (2 : ℝ) ^ (-40 * P) ≤ size) (hH : 0 ≤ H) (hsize : size ≤ (2 : ℝ) ^ H) :
    let σ := fun v => algebraMap F (K v)
    let sample := fun (v : ↥s) u => (shift v.val u).map (MvPolynomial.map (σ v))
    let corr := fun (v : ↥s) u => (correction v.val u).map (σ v)
    let E := fun (v : ↥s) u => (Ashift u).map (σ v) - original v u +
      (sample v u).map (eval (x v)) * (1 - corr v u)
    let L := Real.log p / Real.log 2
    let e := ⌈H / L⌉₊
    let m := 2 * e + ⌈40 * P / L⌉₊ + 1
    (∀ v u i j, ‖σ v (Ashift u i j)‖ ≤ size) →
    (∀ v u i j, ‖(original v u - (sample v u).map (eval (x v))) i j‖ ≤ (2 : ℝ) ^ (-40 * P)) →
    (∀ v u i j, ‖((sample v u).map (eval (x v)) * corr v u) i j‖ ≤ (2 : ℝ) ^ H) →
    (∀ (v : ↥s) (z : K v), ‖z‖ ≤ 1 → ∀ R : ℝ,
      disc ≤ R + w v * (-Real.log ((p : ℝ) ^ m)) →
      ∃ a : F, (∀ l : HeightOneSpectrum (𝓞 F), l ≠ prime v → l.valuation F a ≤ 1) ∧
        ‖σ v a - z‖ ≤ ‖(p : K v) ^ m‖ ∧ ∀ τ : F →+* ℂ, ‖τ a‖ ≤ Real.exp R) →
    ∃ lift : Ideal (𝓞 F) → Shift → Matrix I I F,
      ∃ D : Ideal (𝓞 F), D = Ideal.span {(↑(p ^ (2 * e)) : 𝓞 F)} ∧ D ≠ ⊥ ∧
      normalizedLogNorm D = (2 * (e : ℝ)) * Real.log p ∧
      (∀ (v : ↥s) u i j, IdealClears D (lift v.val u i j)) ∧
      (∀ (v : ↥s) u i j (τ : F →+* ℂ), ‖τ (lift v.val u i j)‖ ≤
        ((E v u).rank : ℝ) * (Real.exp disc * (p : ℝ) ^ m / (p : ℝ) ^ e) ^ 2) ∧
      (∀ (v : ↥s) u, ((lift v.val u).map (σ v)).rank ≤ (E v u).rank) ∧
      (∀ (v : ↥s) u i j, localPair size ((2 : ℝ) ^ (-40 * P)) (σ v (Ashift u i j))
        (eval (x v) ((sample v u * (corr v u).map C +
          ((lift v.val u).map (σ v)).map C : Matrix I I (MvPolynomial V (K v))) i j))) ∧
      jointEnvelope (K := F) (fun z => ∃ v : ↥s, ∃ u i j d,
        ((shift v.val u * (correction v.val u).map C + (lift v.val u).map C :
          Matrix I I (MvPolynomial V F)) i j).coeff d = z)
        (Hraw + HU + (2 * (e : ℝ) * Real.log p + Real.log (max 1
          ((Fintype.card I : ℝ) * (Real.exp disc * (p : ℝ) ^ m / (p : ℝ) ^ e) ^ 2))) +
          Real.log ((Fintype.card I : ℝ) + 1)) ∧
      ∀ (v : ↥s) u, ((shift v.val u * (correction v.val u).map C +
        (lift v.val u).map C).map (MvPolynomial.map (σ v))) =
          sample v u * (corr v u).map C + ((lift v.val u).map (σ v)).map C := by
  intro σ sample corr E L e m hl ht hc fw
  obtain ⟨lift,D,hD,hn,hlog,clear,arch,rank,pair,base⟩ :=
    shiftReplacement s K ultra p H P disc w hw prime compatible Ashift shift correction
      original x size hs hH hsize hl ht hc fw
  refine ⟨lift,D,hD,hn,hlog,clear,arch,rank,pair,?_,base⟩
  have harch (a : ↥s × Shift) (i j : I) (τ : F →+* ℂ) :
      ‖τ (lift a.1.val a.2 i j)‖ ≤
        (Fintype.card I : ℝ) * (Real.exp disc * (p : ℝ) ^ m / (p : ℝ) ^ e) ^ 2 := by
    refine (arch a.1 a.2 i j τ).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact_mod_cast Matrix.rank_le_card_width (E a.1 a.2)
  simpa only [Prod.exists] using
    shiftReplacementHeight p e hp.out.pos (fun a : ↥s × Shift => shift a.1.val a.2)
      (fun a => correction a.1.val a.2) (fun a => lift a.1.val a.2) D hD
      (fun a => clear a.1 a.2) _ harch Hraw HU
      (by simpa only [Prod.exists] using hraw) (by simpa only [Prod.exists] using hU)

end Q484.Tensor


