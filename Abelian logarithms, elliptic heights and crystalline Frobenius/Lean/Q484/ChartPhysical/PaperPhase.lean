import Q484.CompareFull.LocalModel
import Q484.FourierCut.NodePhase
import Q484.Readout.ShiftGridInverse
import Q484.Readout.NodeCenters

namespace Q484.ChartPhysical
open Q484.CompareFull Q484.FourierCut Q484.General Q484.Main Q484.Readout
open Q484.Smooth Q484.Stopping Q484.TraceNext Q484.Upper
open scoped Fin.CommRing
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

theorem paperPhaseOfShift {N d J : ℕ} [NeZero N] {G K : Type} [Group G] [Field K]
    (τ : K →+* ℂ) (χ : G → G →* Kˣ) (q : G → Fin d → ZMod N)
    (hq : Function.Bijective q) (point : G → Fin d → ℝ)
    (hp : ∀ (u : Fin d → ℤ) (y : G),
      τ (globalShiftChar χ q hq (fun j => (u j : ZMod N)) y : K) = realPhase (point y) u)
    (x : JetIndex d J × G) (y : G) :
    (localCharacter τ χ x.2 y : ℂ) = realPhase (point y) (singleFreq q x) := by
  have hx : (fun j => (singleFreq q x j : ZMod N)) = q x.2 := by
    funext j
    simp [singleFreq]
  have h := hp (singleFreq q x) y
  unfold globalShiftChar at h
  have he : (Equiv.ofBijective q hq).symm (q x.2) = x.2 :=
    (Equiv.ofBijective q hq).symm_apply_apply x.2
  rw [hx, he] at h
  exact h

variable {n N : ℕ} [NeZero N] {Γ E K : Type} [Group Γ] [AddCommGroup E]
    [DistribMulAction Γ E] [Field K]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : Γ, g • (N • Q) = N • Q)
local notation "d" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "G" => Multiplicative (FullGrid (Fin n) N)

theorem paperPhase (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (χ : G → G →* Kˣ)
    (hpair : ∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (u : Fin d → ℤ) (y : G),
      τ₀ (globalShiftChar χ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
        (fun j => (u j : ZMod N)) y : K) = Complex.exp (2 * Real.pi * Complex.I *
          (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
            (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N))
    (g : Γ) :
    ∃ A : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
      A.val = shiftGridMatrix label hi ho Q hf g (flattenShift n) ∧
      ∀ (τ : K →+* ℂ) (κ : (ZMod N)ˣ), τ ζ = ZMod.stdAddChar κ.val →
      let q := globalFrequencies κ (↑A⁻¹)
        (fun _ : Unit × Unit => fun x => (shiftQ (flattenShift n) N x).toAdd) ((),())
      Function.Bijective q ∧
      ∀ (e : G ≃* G) (J : ℕ) (x : JetIndex d J × G) (y : G),
      (localCharacter τ (dualCharacter χ e) x.2 y : ℂ) =
        realPhase (Q484.FourierCut.gridPoint (flattenOne n N
          (fullGridPerm label hi ho Q hf g (e.symm y).toAdd))) (singleFreq q x) := by
  obtain ⟨D,hD,hD'⟩ := shiftGridMatrix_inverse label hi ho Q hf g (flattenShift n)
  refine ⟨⟨_, D, hD', hD⟩, rfl, ?_⟩
  intro τ κ hκ q
  let B := shiftGridMatrix label hi ho Q hf g (flattenShift n)
  let f := dualGrid label hi ho Q hf g (flattenShift n) κ
  have eq : q = f := by
    funext x
    have he : Matrix.vecMul (f x) B = (κ : ZMod N) • (shiftQ (flattenShift n) N x).toAdd :=
      funext (dualGrid_matrix label hi ho Q hf g (flattenShift n) κ x)
    change Matrix.vecMul ((κ : ZMod N) • (shiftQ (flattenShift n) N x).toAdd) D = f x
    rw [← he, Matrix.vecMul_vecMul, show B * D = 1 from hD', Matrix.vecMul_one]
  rw [eq]
  have hq := dualGrid_bijective label hi ho Q hf g (flattenShift n) κ
  refine ⟨hq, ?_⟩
  intro e J x y
  exact paperPhaseOfShift τ (dualCharacter χ e) f hq
    (fun y => Q484.FourierCut.gridPoint (flattenOne n N
      (fullGridPerm label hi ho Q hf g (e.symm y).toAdd)))
    (nodeCharacter label hi ho Q hf τ₀ ζ hζ h₀ χ hpair τ g κ hκ e hq) x y

theorem paperSamplePhase (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (χ : G → G →* Kˣ)
    (hpair : ∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (u : Fin d → ℤ) (y : G),
      τ₀ (globalShiftChar χ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
        (fun j => (u j : ZMod N)) y : K) = Complex.exp (2 * Real.pi * Complex.I *
          (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
            (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N))
    (p : (Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N)) (b : Fin n → ZMod N) :
    let f := AddMonoidHom.id (Fin n → ZMod N)
    let ho₀ : ∀ y, N • y = 0 → ∃ v, f v = y := fun y _ => ⟨y,rfl⟩
    ∃ A : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
      A.val = shiftGridMatrix (nodeLabel f) (nodeLabel_inj f Function.injective_id)
        (nodeLabel_onto f ho₀) (0,1) (nodeFixed (Fin n → ZMod N) N)
        (nodeAction f p b) (flattenShift n) ∧
      ∀ (τ : K →+* ℂ) (κ : (ZMod N)ˣ), τ ζ = ZMod.stdAddChar κ.val →
      let q := globalFrequencies κ (↑A⁻¹)
        (fun _ : Unit × Unit => fun x => (shiftQ (flattenShift n) N x).toAdd) ((),())
      Function.Bijective q ∧
      ∀ (J : ℕ) (x : JetIndex d J × G) (y : G),
      (localCharacter τ (dualCharacter χ (markMulEquiv b)) x.2 y : ℂ) =
        realPhase (Q484.FourierCut.gridPoint (flattenOne n N
          (nodeCenterPerm p.toEquiv y.toAdd))) (singleFreq q x) := by
  intro f ho₀
  obtain ⟨A,hA,run⟩ := paperPhase (nodeLabel f) (nodeLabel_inj f Function.injective_id)
    (nodeLabel_onto f ho₀) (0,1) (nodeFixed (Fin n → ZMod N) N) τ₀ ζ hζ h₀ χ hpair
    (nodeAction f p b)
  refine ⟨A,hA,?_⟩
  intro τ κ hκ q
  obtain ⟨hq,hphase⟩ := run τ κ hκ
  refine ⟨hq,?_⟩
  intro J x y
  have he := hphase (markMulEquiv b) J x y
  rw [node_perm_inv f Function.injective_id ho₀ p b y] at he
  unfold f at he
  rw [nodeCenterPerm_fullGrid] at he
  exact he

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.paperPhase
#print axioms Q484.ChartPhysical.paperSamplePhase
