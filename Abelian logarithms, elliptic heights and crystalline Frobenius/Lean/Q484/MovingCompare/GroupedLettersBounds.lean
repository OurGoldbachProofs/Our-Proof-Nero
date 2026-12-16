import Q484.Local.CorrectedEnvelope
import Q484.Local.GroupArch
import Q484.Local.GroupedCorrection
import Q484.MovingCompare.EnvelopeSize

namespace Q484.MovingCompare
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField

set_option maxHeartbeats 2400000 in
theorem grouped_letters_bounds {F G I D V S : Type} [Field F] [NumberField F]
    [DecidableEq G] [Fintype G] [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I]
    (fw : complexBallApproximation F)
    (t : G → ℕ) (T B c : ℕ) (ht : ∀ g, t g ≤ T)
    (r : G → Finset (FinitePlace F))
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (Mf : G → FinitePlace F → ℝ) (Ma : G → InfinitePlace F → ℝ)
    (f : ∀ g, Fin (t g) → FinitePlace F → ℝ) (a : ∀ g, Fin (t g) → InfinitePlace F → ℝ)
    (H : ℝ) (hh : 0 ≤ H)
    (hc : ∀ g l, (bad g l).card ≤ c)
    (hs : ∀ g l, l ∉ r g → bad g l = ∅)
    (htwo : ∀ g (l : FinitePlace F), l ∉ r g → l ((2 : F)^B) = 1)
    (hone : ∀ g l, l ∉ r g → Mf g l = 1)
    (hval : ∀ g (l : FinitePlace F), l ∈ r g → ∃ x : F, x ≠ 0 ∧ l x = Mf g l)
    (hm : ∀ g l, 1 ≤ Mf g l) (hm' : ∀ g l, 0 < Ma g l)
    (hf : ∀ g l, l ∈ r g → Real.log (Mf g l) ≤ ∑ i, f g i l)
    (ha : ∀ g l, Real.log (Ma g l) ≤ ∑ i, a g i l)
    (hrow : ∀ g i, coefficientCost (r g) (f g i) (a g i) ≤ H)
    (hb : ballThreshold F + T * H ≤ B * Real.log 2)
    (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V F))
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hcinf : ∀ g l, (bad' g l).card ≤ c)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (full : ∀ g (l : FinitePlace F) u d i k r, l ((raw u g (i,k) (i,r)).coeff d) ≤ Mf g l)
    (reg : ∀ g (l : FinitePlace F) u d i, i ∉ bad g l → ∀ k r,
      l ((raw u g (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l)
    (full' : ∀ g (l : InfinitePlace F) u d i k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ Ma g l)
    (reg' : ∀ g (l : InfinitePlace F) u d i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((T : ℝ)+1)^c * (((T : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax)
    {Ξ : Type} (letter : Ξ → S) (degree : Ξ → V →₀ ℕ) :
    let Z := fun i => (sumGrid idx (raw (letter i))).map (fun p => p.coeff (degree i))
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix I I F, (1 - U).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      jointEnvelope (fun z => ∃ i j k, (Z i * U) j k = z) height ∧
      (∀ (w : FinitePlace F) i j k, w ((Z i * U) j k) ≤
        max (w ((2 : F)^B))⁻¹ ((2:ℝ)^b w * (w ((T.factorial : F)^c))⁻¹)) ∧
      (∀ (w : InfinitePlace F) i j k, ‖w.embedding ((Z i * U) j k)‖ ≤
        (2:ℝ)^aa w + c * (((T:ℝ)+1)^c * ((2:ℝ)^aa w * ((T:ℝ)+1)^c + 1))) ∧
      ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ normalizedLogNorm J ≤ height ∧
      (∀ i j k, IdealClears J ((Z i * U) j k)) ∧
      ∀ {n l length : ℕ} {x budget bound : ℝ} (digits : Fin (n*l) × Bool → ℤ → List Ξ),
        (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t u).length ≤ length) →
        ((Fintype.card I : ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^length ≤ bound →
        (length : ℝ) * height ≤ budget * Real.log 2 →
        Nonempty (WordSize (n := n) (l := l) x (fun i => Z i * U) digits budget bound) := by
  intro Z height
  have chooseOne (g : G) := commonApproximant fw.real (r g) (bad g) (bad' g) (Mf g) (Ma g) B c
    (hs g) (fun l hl => by rw [htwo g l hl, hone g l hl, inv_one, div_one])
    (hval g) (hm' g)
    (markedRadiusBudget (r g) (Mf g) (Ma g) B (t g * H) (fun l => zero_lt_one.trans_le (hm g l))
      (htwo g) (markedRowCost (r g) (f g) (a g) (Mf g) (Ma g) H (hf g) (ha g) (hrow g))
      ((add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht g)) hh) _).trans hb))
  choose L hv hv' using chooseOne
  let U := sumGrid idx (fun g => reindexedCorrection (Equiv.refl _) (L g))
  have hrank := group_correction_rank idx L
  obtain ⟨hu,hl⟩ := group_arch_bounds t T c ht bad' hcinf
  have hx : 0 ≤ ((T : ℝ)+1)^c := by positivity
  obtain ⟨hfinite,hinfinite⟩ := grouped_height idx L raw B T b aa _ _ hx hx ht bad bad' Mf Ma
    (fun g l => zero_lt_one.trans_le (hm g l)) hm' hc hcinf hu hl hv hv'
    block full reg full' reg'
  have env := corrected_family_envelope (fun u => sumGrid idx (raw u)) (fun _ => U)
    B T c b aa _ _ A Hbudget hx hA hcst hb₀ haa hbudget hfinite hinfinite
  have hz : jointEnvelope (fun z => ∃ i j k, (Z i * U) j k = z) height := by
    obtain ⟨ff,aa₀,hf₀,ha₀,hf₁,ha₁,hc₁⟩ := env
    have incl : ∀ z, (∃ i j k, (Z i * U) j k = z) →
        ∃ v i j d, ((sumGrid idx (raw v) * U.map C : Matrix I I (MvPolynomial V F)) i j).coeff d = z := by
      rintro _ ⟨i,j,k,rfl⟩
      refine ⟨letter i,j,k,degree i,?_⟩
      have hmul (p : MvPolynomial V F) (u : F) :
          (p * C u).coeff (degree i) = p.coeff (degree i) * u := by
        rw [mul_comm, coeff_C_mul, mul_comm]
      simp only [Z, Matrix.mul_apply, Matrix.map_apply, MvPolynomial.coeff_sum, hmul]
    exact ⟨ff,aa₀,hf₀,ha₀,fun l z h => hf₁ l z (incl z h),fun l z h => ha₁ l z (incl z h),hc₁⟩
  obtain ⟨J,hJ,hcost,hclear⟩ := hz.ideal
  refine ⟨U,hrank,hz,(fun w i j k => hfinite w (letter i) j k (degree i)),
    (fun w i j k => hinfinite w (letter i) j k (degree i)),J,hJ,hcost,
    (fun i j k => hclear _ ⟨i,j,k,rfl⟩),?_⟩
  intro n l length x budget bound digits hlen hbound hlog
  refine ⟨⟨J,hJ,length,((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))),by positivity,hlen,?_,?_,hbound,?_⟩⟩
  · exact fun _ _ _ i _ j k => hclear _ ⟨i,j,k,rfl⟩
  · intro _ _ _ i _ σ j k
    have he := hinfinite (InfinitePlace.mk σ) (letter i) j k (degree i)
    rw [InfinitePlace.norm_embedding_eq] at he
    refine he.trans ?_
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (hmax (InfinitePlace.mk σ))
    gcongr
  · exact (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg length)).trans hlog

end Q484.MovingCompare
