import Q484.JointCrystal.CurveTail
import Q484.Main.StopSpace

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Criterion
open Q484.General Q484.Scales Filter
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {I K : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
local notation "J" => PairIndex I

def CurveInitialInput (e₀ : ℤ) (mp : MarkIndex I J → K)
    (B : Matrix (Fin 2) (Fin 2) K) (U : Matrix (Fin 2) (Fin 2) ℂ) (x : Col I J → ℂ) : Prop :=
  ∀ (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (a : MarkIndex I J ⊕ Fin 5 → ℕ), anchorValue p a ≠ 0 →
    let k := 2 * degreeBound p
    let d := Fintype.card (FrameWord I J k)
    let w := tensorPower k x
    let e : FrameWord I J k := fun _ => .scalar
    let G := symmetryForms (Col I J) k
    ∃ (k₀ l b : ℕ)
      (δ : ℝ) (P : ℕ → ℕ → Finset ℕ),
      0 < k₀ ∧ l.Prime ∧ 0 < b ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ᶠ r in atTop, ∀ j < d, P r j ⊆ Q484.Main.primeWindowSet (window b r j) ∧
        δ * ((Q484.Main.primeWindowSet (window b r j)).card : ℝ) ≤ ((P r j).card : ℝ)) ∧
      ∀ (j q : ℕ → ℕ) (S : ℕ → Finset ℕ),
        Tendsto (fun r => Q484.Main.stageSize d (level b d r) (j r)) atTop atTop →
        Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
        (∀ᶠ r in atTop, DenseSelectedAt e w G k₀ l b d r (j r) (q r) (S r)) →
        (∀ᶠ r in atTop, S r = P r (j r)) →
        Tendsto (fun r => window b r (j r)) atTop atTop →
        (∀ᶠ r in atTop, ∀ l ∈ S r, window b r (j r) ≤ l) →
        let N := fun r => (Q484.Main.sampledIndex
          (stageSystem w G d (level b d) (cutoff b) r (j r)) (S r) (q r))^k₀
        ∀ [∀ r, ∀ t : ↥(S r), Fact t.val.Prime] [∀ r, NeZero (N r)],
        (∀ r, ∀ t : ↥(S r), t.val ∣ N r) →
        Nonempty (CurveNodeModels e₀ e w G k₀ b d j q S) ∧
        ∃ (D : ℕ) (m : ℕ → ℕ), Tendsto m atTop atTop ∧
          (∀ᶠ r in atTop, prevBits b r (j r) ≤ (m r)^3 ∧
            m r ≤ Q484.Main.stageSize d (level b d r) (j r)) ∧
          ∀ᶠ r in atTop,
            let F := stageSystem w G d (level b d) (cutoff b) r (j r)
            ∃ N ≤ (m r)^D, ∃ y : Node I J N, (∀ i, (y i).val = a i) ∧
            ∃ (c : Node I J N → Cross I J ℂ) (c₀ z : Cross I J K),
              Nonempty (Arithmetic (equationSpace ℂ F) (frameForm (coeff p))
                (physicalJet k U c (gridValue p) y) (m r)
                (receivingJet p mp B c₀ z y =
                  Q484.Readout.pureCoordinates k (jetDirection I J K)))

theorem curve_scalar_tensor (k : ℕ) (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (x : Col I J → ℂ) (hx : ∀ t, pureColumn t → x t = unmarkedColumns V U t) :
    tensorPower k x (fun _ => .scalar) = U.det^k := by
  have hs : x .scalar = U.det := hx .scalar trivial
  simp [tensorPower, hs]

theorem curve_symmetry_zero (k : ℕ) (x : Col I J → ℂ) :
    ∀ f ∈ symmetryForms (Col I J) k, integralForm ℂ f (tensorPower k x) = 0 := by
  rintro f ⟨w, π, rfl⟩
  rw [equality_form, sub_eq_zero]
  exact (Equiv.prod_comp π (fun i => x (w i))).symm

theorem CurveInitialInput.tail {e₀ : ℤ} {mp : MarkIndex I J → K}
    {B : Matrix (Fin 2) (Fin 2) K} {U V : Matrix (Fin 2) (Fin 2) ℂ} {x : Col I J → ℂ}
    (data : CurveInitialInput e₀ mp B U x) (hu : U.det ≠ 0)
    (hx : ∀ t, pureColumn t → x t = unmarkedColumns V U t) :
    CurveTailInput e₀ mp B U x := by
  intro p a ha k d w
  obtain ⟨k₀,l,b,δ,P,h⟩ := data p a ha
  refine ⟨fun _ => .scalar, symmetryForms (Col I J) k, k₀,l,b,δ,P,?_,
    fun _ hf i => Q484.Main.symmetric_form_bound hf i, curve_symmetry_zero k x, h⟩
  change tensorPower k x (fun _ => .scalar) ≠ 0
  rw [curve_scalar_tensor k U V x hx]
  exact pow_ne_zero k hu

theorem physical_of_curveInitial (e₀ : ℤ) (mp : MarkIndex I J → K)
    (B : Matrix (Fin 2) (Fin 2) K) (U V : Matrix (Fin 2) (Fin 2) ℂ) (x : Col I J → ℂ)
    (he : U.det = V.det) (hu : U.det ≠ 0)
    (hx : ∀ t, pureColumn t → x t = unmarkedColumns V U t)
    (data : CurveInitialInput e₀ mp B U x) : PhysicalByDegree mp B U :=
  physical_of_curveTail e₀ mp B U V x he hu hx (data.tail hu hx)

end Q484.JointCrystal

