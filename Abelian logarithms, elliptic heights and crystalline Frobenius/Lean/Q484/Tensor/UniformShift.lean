import Q484.Local.ShiftDegree
import Q484.Tensor.ShiftReplacement
import Q484.Local.UniformHeightReplacement

namespace Q484.Tensor
open Q484.Local Q484.Smooth MvPolynomial NumberField IsDedekindDomain
open scoped NumberField

private theorem mappedShiftDegree {F K V : Type} [Field F] [Field K]
    (σ : F →+* K) (q : MvPolynomial V F) :
    (MvPolynomial.map σ q).totalDegree ≤ q.totalDegree := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_mono
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hd
  exact MvPolynomial.mem_support_iff.mpr (fun h => hd (by rw [h, map_zero]))

set_option maxHeartbeats 2200000 in
theorem uniformShift {F I V Shift : Type} [Field F] [NumberField F]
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
    (degree : ℕ) (hdeg : ∀ (v : ↥s) u i j, (shift v.val u i j).totalDegree ≤ degree)
    (B t c : ℕ) (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (X Y A Hbudget : ℝ) (hx : 0 ≤ X) (ha : 0 ≤ A)
    (hcst : 1 + c * (X * (Y + 1)) ≤ (2 : ℝ) ^ A)
    (hb : ∀ w, 0 ≤ b w) (ha' : ∀ w, 0 ≤ a w)
    (hbudget : ∀ r, coefficientCost r b a ≤ Hbudget)
    (hfin : ∀ (l : FinitePlace F) (v : ↥s) u i j (d : V →₀ ℕ),
      l ((((shift v.val u).map (fun q => q.coeff d)) * correction v.val u : Matrix I I F) i j) ≤
        max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b l * (l ((t.factorial : F) ^ c))⁻¹))
    (hinf : ∀ (l : InfinitePlace F) (v : ↥s) u i j (d : V →₀ ℕ),
      ‖l.embedding ((((shift v.val u).map (fun q => q.coeff d)) * correction v.val u : Matrix I I F) i j)‖ ≤
        (2 : ℝ) ^ a l + c * (X * ((2 : ℝ) ^ a l * Y + 1)))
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
        ((B + Hbudget + Real.log ((t.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 + (2 * (e : ℝ) * Real.log p + Real.log (max 1
          ((Fintype.card I : ℝ) * (Real.exp disc * (p : ℝ) ^ m / (p : ℝ) ^ e) ^ 2))) +
          Real.log 2) ∧
      (∀ (v : ↥s) u i j, (MvPolynomial.map (σ v) (shift v.val u i j)).totalDegree ≤ degree) ∧
      ∀ (v : ↥s) u, ((shift v.val u * (correction v.val u).map C +
        (lift v.val u).map C).map (MvPolynomial.map (σ v))) =
          sample v u * (corr v u).map C + ((lift v.val u).map (σ v)).map C := by
  intro σ sample corr E L e m hl ht hc fw
  obtain ⟨lift,D,hD,hn,hlog,clear,arch,rank,pair,base⟩ :=
    shiftReplacement s K ultra p H P disc w hw prime compatible Ashift shift correction
      original x size hs hH hsize hl ht hc fw
  refine ⟨lift,D,hD,hn,hlog,clear,arch,rank,pair,?_,?_,base⟩
  · let raw := fun z : ↥s × Shift => shift z.1.val z.2
    let U := fun z : ↥s × Shift => correction z.1.val z.2
    let f := fun z : ↥s × Shift => lift z.1.val z.2
    have hcorr := corrected_family_envelope raw U B t c b a X Y A Hbudget hx ha hcst hb ha'
      hbudget (fun l z => hfin l z.1 z.2) (fun l z => hinf l z.1 z.2)
    have hf := family_lift_envelope p e hp.out.pos f D hD (fun z => clear z.1 z.2)
      (F := fun z => K z.1) (fun z => E z.1 z.2)
      (Real.exp disc * (p : ℝ) ^ m / (p : ℝ) ^ e) (fun z => arch z.1 z.2)
    simpa only [Prod.exists, raw, U, f] using
      family_corrected_envelope (fun z => raw z * (U z).map C) f _ _ hcorr hf
  · intro v u i j
    exact (mappedShiftDegree (σ v) (shift v.val u i j)).trans (hdeg v u i j)

set_option maxHeartbeats 2200000 in
theorem uniformTruncatedShift {F I V Shift : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (s : Finset (Ideal (𝓞 F))) (K : ↥s → Type) [∀ v, NormedField (K v)]
    [∀ v, Algebra F (K v)]
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (K v)] (H P disc : ℝ)
    (w : ↥s → ℝ) (hw : ∀ v, w v ≤ 1)
    (prime : ↥s → HeightOneSpectrum (𝓞 F))
    (compatible : ∀ v (a : F), ‖algebraMap F (K v) a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (Ashift : Shift → Matrix I I F)
    (A₀ J : ℕ)
    (terms : Ideal (𝓞 F) → Shift → I → I → Finset ((V →₀ ℕ) × (V →₀ ℕ) × (V →₀ ℕ)))
    (coeff : Ideal (𝓞 F) → Shift → I → I → ((V →₀ ℕ) × (V →₀ ℕ) × (V →₀ ℕ)) → F)
    (correction : Ideal (𝓞 F) → Shift → Matrix I I F)

    (B t c : ℕ) (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (X Y A Hbudget : ℝ) (hx : 0 ≤ X) (ha : 0 ≤ A)
    (hcst : 1 + c * (X * (Y + 1)) ≤ (2 : ℝ) ^ A)
    (hb : ∀ w, 0 ≤ b w) (ha' : ∀ w, 0 ≤ a w)
    (hbudget : ∀ r, coefficientCost r b a ≤ Hbudget)
    (hfin : ∀ (l : FinitePlace F) (v : ↥s) u i j (d : V →₀ ℕ),
      l ((((truncatedShift A₀ J terms coeff v.val u).map (fun q => q.coeff d)) * correction v.val u : Matrix I I F) i j) ≤
        max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b l * (l ((t.factorial : F) ^ c))⁻¹))
    (hinf : ∀ (l : InfinitePlace F) (v : ↥s) u i j (d : V →₀ ℕ),
      ‖l.embedding ((((truncatedShift A₀ J terms coeff v.val u).map (fun q => q.coeff d)) * correction v.val u : Matrix I I F) i j)‖ ≤
        (2 : ℝ) ^ a l + c * (X * ((2 : ℝ) ^ a l * Y + 1)))
    (original : ∀ v, Shift → Matrix I I (K v)) (x : ∀ v, V → K v)
    (size : ℝ) (hs : (2 : ℝ) ^ (-40 * P) ≤ size) (hH : 0 ≤ H) (hsize : size ≤ (2 : ℝ) ^ H) :
    let σ := fun v => algebraMap F (K v)
    let sample := fun (v : ↥s) u => (truncatedShift A₀ J terms coeff v.val u).map (MvPolynomial.map (σ v))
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
        ((truncatedShift A₀ J terms coeff v.val u * (correction v.val u).map C + (lift v.val u).map C :
          Matrix I I (MvPolynomial V F)) i j).coeff d = z)
        ((B + Hbudget + Real.log ((t.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 + (2 * (e : ℝ) * Real.log p + Real.log (max 1
          ((Fintype.card I : ℝ) * (Real.exp disc * (p : ℝ) ^ m / (p : ℝ) ^ e) ^ 2))) +
          Real.log 2) ∧
      (∀ (v : ↥s) u i j, (MvPolynomial.map (σ v) (truncatedShift A₀ J terms coeff v.val u i j)).totalDegree ≤ A₀ + 2 * (J - 1)) ∧
      ∀ (v : ↥s) u, ((truncatedShift A₀ J terms coeff v.val u * (correction v.val u).map C +
        (lift v.val u).map C).map (MvPolynomial.map (σ v))) =
          sample v u * (corr v u).map C + ((lift v.val u).map (σ v)).map C :=
  uniformShift s K ultra p H P disc w hw prime compatible Ashift
    (truncatedShift A₀ J terms coeff) correction (A₀ + 2 * (J - 1))
    (fun v => truncatedShift_degree A₀ J terms coeff v.val)
    B t c b a X Y A Hbudget hx ha hcst hb ha' hbudget hfin hinf original x size hs hH hsize

end Q484.Tensor


