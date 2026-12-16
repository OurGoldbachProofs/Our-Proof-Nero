import Q484.MixedFull.RestoreBox
import Q484.CompareFull.LocalModel

namespace Q484.Mixed
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {F G : Type} [Field F] [Group G] [Fintype G] [DecidableEq G]
variable {k d m : ℕ} [NeZero (m^k)]
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)
local notation "I₀" => (JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))

theorem model_of_boxes (D E : ℝ) (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (direction : (Fin k → Fin d) → ℂ) (τ : F →+* ℂ)
    (q : R₀ → G → Fin d → ZMod (m^k)) (χ : R₀ → G → G →* Fˣ)
    (h₀ : (Fin k → Fin d) → F) (ζ : F)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (κ : (ZMod (m^k))ˣ) (M V : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hχ : ∀ r, Function.Injective (χ r))
    (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (hVM : ∀ t, V t * M t = 1)
    (hdir : globalFullTransform M (fun i => τ (h₀ i)) = direction)
    (hh : ∀ i, ‖τ (h₀ i)‖ ≤ (m:ℝ)^power)
    (hM : ∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power)
    (hV : ∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power)
    (L R : ℕ) (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ m^k) :
    let P := (m:ℝ)*D^(2*exponent d k)
    let q' := globalFrequencies κ (↑g⁻¹) q
    (3 * (L * R ^ 40) : ℕ) ≤ P*(smoothR m)^C →
    ∀ (e : R₀ → G ≃ (Fin d → Fin (m^k))), (∀ r x j, (e r x j).val = (q' r x j).val) →
    (∀ r u,
      let b := Equiv.prodCongr (Equiv.refl (JetIndex d (jetOrder m))) (e r).symm
      let U := simplexSampleU (RingHom.id ℂ) (localCharacter τ (χ r)) (jetOrder m) (M r.1) (q' r)
      let W := simplexSampleD (RingHom.id ℂ) (localCharacter τ (χ r)) (jetOrder m) (V r.1) (q' r)
      ∃ (err : Matrix A₀ A₀ ℂ) (B Z : Matrix I₀ I₀ ℂ),
      W.submatrix b id * ((left r u).map τ - err) * U.submatrix id b = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      (Z.rank : ℝ) ≤ K*((smoothR m)^30)⁻¹*Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(target.elim 2 (fun t => max (E+3) t + 4)))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(P*(smoothR m)^C)) →
    LocalModel D E target power K C g direction τ q χ h₀ ζ left := by
  intro P q' hside e he boxes
  let b := fun r => Equiv.prodCongr (Equiv.refl (JetIndex d (jetOrder m))) (e r).symm
  choose err B Z cut diag rank small norm using boxes
  refine ⟨κ,M,V,3*(L*R^40),JetIndex d (jetOrder m) × (Fin d → ℕ),
    fun r x => frequencyBox L R ((b r).symm x),
    fun r u => (B r u).submatrix (b r).symm (b r).symm,
    hζ,hVM,hdir,hh,hM,hV,Nat.succ_le_of_lt (by positivity),hside,?_,?_,?_,?_⟩
  · intro r x y eq j
    exact box_diameter (q' r) (e r) (he r) hl hr hn x y eq j
  · intro r u i j nz
    by_contra ne
    exact nz (diag r u _ _ ne)
  · intro r u i j
    exact (operator_entry (B r u) ((b r).symm i) ((b r).symm j)).trans (norm r u)
  · intro r u U W
    let ψ := localCharacter τ (χ r)
    have inv : U * W = 1 :=
      (multiSample_inverse (simplexP (RingHom.id ℂ) ψ) (simplexQ (RingHom.id ℂ) ψ)
        (fun x (i : JetIndex d (jetOrder m)) => simplexNode (M r.1) (q' r x) i)
        (fun x => simplexInverse (J := jetOrder m) (simplexInterpolant (V r.1) (q' r x)))
        (simplexFourier (RingHom.id ℂ) ψ (localCharacter_injective τ _ (hχ r))).1
        (fun x => simplexInterpolant_inverse (M r.1) (V r.1) (hVM r.1) (q' r x))).2
    obtain ⟨Y,hy,hY⟩ := restore_box (b r) ((left r u).map τ) (err r u) U W
      (B r u) (Z r u) inv (cut r u)
    exact ⟨Y,err r u,hy,(Nat.cast_le.mpr hY).trans (rank r u),
      fun i j => (operator_entry _ i j).trans (small r u)⟩

end Q484.Mixed
