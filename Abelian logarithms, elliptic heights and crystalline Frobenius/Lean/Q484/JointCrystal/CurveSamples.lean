import Q484.JointCrystal.CurveNodeTests

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Criterion
open Q484.General Q484.Scales Filter
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {I K : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
local notation "J" => PairIndex I

def CurveSampleInput (e₀ : ℤ) (mp : MarkIndex I J → K)
    (B : Matrix (Fin 2) (Fin 2) K) (U : Matrix (Fin 2) (Fin 2) ℂ) (x : Col I J → ℂ) : Prop :=
  ∀ (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (a : MarkIndex I J ⊕ Fin 5 → ℕ), anchorValue p a ≠ 0 →
    let k := 2 * degreeBound p
    let d := Fintype.card (FrameWord I J k)
    let w := tensorPower k x
    ∃ (e : FrameWord I J k) (G : Set (FrameWord I J k → ℤ)) (k₀ l b : ℕ)
      (δ : ℝ) (P : ℕ → ℕ → Finset ℕ),
      w e ≠ 0 ∧ (∀ f ∈ G, ∀ i, (f i).natAbs ≤ 1) ∧
      (∀ f ∈ G, integralForm ℂ f w = 0) ∧ 0 < k₀ ∧ l.Prime ∧ 0 < b ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ᶠ r in atTop, ∀ j < d, P r j ⊆ Q484.Main.primeWindowSet (window b r j) ∧
        δ * ((Q484.Main.primeWindowSet (window b r j)).card : ℝ) ≤ ((P r j).card : ℝ)) ∧
      ∀ j q : ℕ → ℕ,
        Tendsto (fun r => Q484.Main.stageSize d (level b d r) (j r)) atTop atTop →
        Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
        (∀ᶠ r in atTop, DenseSelectedAt e w G k₀ l b d r (j r) (q r) (P r (j r))) →
        Nonempty (CurveNodeModels e₀ e w G k₀ b d j q (fun r => P r (j r))) ∧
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

theorem physical_of_curveSamples (e₀ : ℤ) (mp : MarkIndex I J → K)
    (B : Matrix (Fin 2) (Fin 2) K) (U V : Matrix (Fin 2) (Fin 2) ℂ) (x : Col I J → ℂ)
    (he : U.det = V.det) (hu : U.det ≠ 0)
    (hx : ∀ t, pureColumn t → x t = unmarkedColumns V U t)
    (data : CurveSampleInput e₀ mp B U x) : PhysicalByDegree mp B U := by
  apply physical_of_curveTests (fun a : J => a.val.1) (fun a => a.val.2) e₀ mp B U V x he hu hx
  apply stoppedComparison_of_dense
  intro p a ha R T
  obtain ⟨e,G,k₀,l,b,δ,P,hw,hG,hz,hk,hl,hb,hδ,hδ1,hP,models⟩ := data p a ha
  obtain ⟨j,q,ht,hd,sel⟩ := dense_selected_sequence e _ hw G hG hz hk hl rfl hb hδ P hP
  obtain ⟨⟨C⟩,D,m,hm,hscale,arith⟩ := models j q ht hd sel
  have tests := C.tests sel R T rfl hδ hδ1 (by
    filter_upwards [hP,sel] with r hp hs
    exact hp _ hs.stage) hb
  refine ⟨e,G,k₀,l,b,_,D,j,q,m,fun r => P r (j r),hm,sel,hscale,?_⟩
  filter_upwards [arith,tests] with r har htest
  obtain ⟨N,hN,y,hy,c,c₀,z,hari⟩ := har
  obtain ⟨S,hs,hcard,hact⟩ := htest
  exact ⟨N,hN,y,hy,S,c,c₀,z,hs,hcard,hact,hari⟩

end Q484.JointCrystal


