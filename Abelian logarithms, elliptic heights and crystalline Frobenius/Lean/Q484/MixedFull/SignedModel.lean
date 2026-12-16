import Q484.MixedFull.SignedSample
import Q484.MixedFull.BoxModel
import Q484.MixedFull.BoxRank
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

open Q484.ChartPhysical Q484.FourierCut

theorem model_of_signed (D E : ℝ) (target : Option ℝ) (power : ℕ) (K C : ℝ)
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
    (L a : ℕ) (hl : 0 < L) (hs : 1 ≤ smoothR m)
    (hn : L * ⌊smoothR m⌋₊ ^ 40 ≤ m^k) (ha : (2:ℝ)^30 * a ≤ K) :
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d k)
    let q' := globalFrequencies κ (↑g⁻¹) q
    (3 * (L * R ^ 40) : ℕ) ≤ P*(smoothR m)^C →
    ∀ (y : R₀ → G → Fin d → ZMod (m^k)),
    (∀ r, Function.Bijective (q' r)) →
    (∀ r x z, τ (χ r x z : F) = ZMod.stdAddChar (dotProduct (q' r x) (y r z))) →
    (∀ r u,
      let basis := signedColumns (jetOrder m) (fun x => gridPoint (residuePoint (y r x)))
        (symbolDirections (M r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map τ - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(target.elim 2 (fun t => max (E+3) t + 4)))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(P*(smoothR m)^C)) →
    LocalModel D E target power K C g direction τ q χ h₀ ζ left := by
  intro R P q' hside y hq hp boxes
  have hr : 0 < R := Nat.floor_pos.mpr hs
  refine model_of_boxes D E target power K C g direction τ q χ h₀ ζ left κ M V hχ hζ hVM
    hdir hh hM hV L R hl hr hn hside (fun r => frequencyEquiv _ (hq r)) (fun _ _ _ => rfl) ?_
  intro r u b U W
  let ψ := localCharacter τ (χ r)
  obtain ⟨inv,err,B,Z,hleft,cut,diag,rank,small,norm⟩ := boxes r u
  have basis := signedSample (jetOrder m) ψ (q' r) (hq r) (y r) (hp r) (M r.1)
  change _ = U.submatrix id b at basis
  rw [basis] at hleft cut
  have pair : U * W = 1 :=
      (multiSample_inverse (simplexP (RingHom.id ℂ) ψ) (simplexQ (RingHom.id ℂ) ψ)
        (fun x (i : JetIndex d (jetOrder m)) => simplexNode (M r.1) (q' r x) i)
        (fun x => simplexInverse (J := jetOrder m) (simplexInterpolant (V r.1) (q' r x)))
        (simplexFourier (RingHom.id ℂ) ψ (localCharacter_injective τ _ (hχ r))).1
        (fun x => simplexInterpolant_inverse (M r.1) (V r.1) (hVM r.1) (q' r x))).2
  have right : U.submatrix id b * W.submatrix b id = 1 := by
    rw [Matrix.submatrix_mul_equiv, pair]
    rfl
  have heq : inv = W.submatrix b id := by
    calc
      _ = inv * (U.submatrix id b * W.submatrix b id) := by rw [right, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,hleft,Matrix.one_mul]
  rw [heq] at cut
  exact ⟨err,B,Z,cut,diag,box_rank_decay hs rank ha,small,norm⟩

end Q484.Mixed
