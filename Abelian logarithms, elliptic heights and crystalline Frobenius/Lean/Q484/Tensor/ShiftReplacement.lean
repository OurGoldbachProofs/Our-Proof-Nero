import Q484.Local.BaseCorrection
import Q484.Tensor.RoundedLifts

namespace Q484.Tensor
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField

set_option maxHeartbeats 1600000 in
theorem shiftReplacement {F I V Shift : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (s : Finset (Ideal (𝓞 F))) (K : ↥s → Type) [∀ v, NormedField (K v)]
    [∀ v, Algebra F (K v)]
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (K v)] (H P disc : ℝ)
    (w : ↥s → ℝ) (hw : ∀ v, w v ≤ 1)
    (prime : ↥s → HeightOneSpectrum (𝓞 F))
    (compatible : ∀ v (a : F), ‖algebraMap F (K v) a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (Ashift : Shift → Matrix I I F)
    (shift : Ideal (𝓞 F) → Shift → Matrix I I (MvPolynomial V F))
    (correction : Ideal (𝓞 F) → Shift → Matrix I I F)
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
      ∀ (v : ↥s) u, ((shift v.val u * (correction v.val u).map C +
        (lift v.val u).map C).map (MvPolynomial.map (σ v))) =
          sample v u * (corr v u).map C + ((lift v.val u).map (σ v)).map C := by
  classical
  intro σ sample corr E L e m hl ht hc fw
  obtain ⟨f, D, hD, hn, hnorm, hclear, harch, hpair⟩ :=
    bounded_polynomial_replacement_principal (K := F) (V := ↥s × Shift) (fun a => K a.1)
      (fun a => ultra a.1) p H P disc (fun a => w a.1) (fun a => hw a.1)
      (fun a => prime a.1) (fun a => compatible a.1) (fun a => (Ashift a.2).map (σ a.1))
      (fun a => original a.1 a.2) (fun a => corr a.1 a.2) (fun a => sample a.1 a.2)
      (fun a => x a.1) size hs (fun a => hl a.1 a.2) (fun a => ht a.1 a.2)
      (fun a => E a.1 a.2) (fun _ => rfl) hH hsize (fun a => hc a.1 a.2) (fun a => fw a.1)
  let lift := fun (v : Ideal (𝓞 F)) (u : Shift) => if hv : v ∈ s then f (⟨v,hv⟩,u) else 0
  have eq (v : ↥s) (u : Shift) : lift v.val u = f (v,u) := dif_pos v.property
  refine ⟨lift,D,hD,hn,hnorm,?_,?_,?_,?_,?_⟩
  · intro v u
    rw [eq]
    exact hclear (v,u)
  · intro v u
    rw [eq]
    exact harch (v,u)
  · intro v u
    rw [eq]
    exact (hpair (v,u)).1
  · intro v u i j
    rw [eq]
    exact ⟨hl v u i j, (hpair (v,u)).2.2 i j, (hpair (v,u)).2.1 i j⟩
  · intro v u
    exact base_correction_map (F := K v) (shift v.val u) (correction v.val u) (lift v.val u)

end Q484.Tensor
