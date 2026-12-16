import Q484.JointCrystal.CurveNodeTests
import Q484.JointCrystal.CurvePoolTail

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Criterion
open Q484.General Q484.Scales Filter
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {I K : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
local notation "J" => PairIndex I

def CurveScaleInput (e₀ : ℤ) (mp : MarkIndex I J → K)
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
        ∃ D : ℕ, ∀ᶠ r in atTop,
          let F := stageSystem w G d (level b d) (cutoff b) r (j r)
          let m := Q484.Main.sampledIndex F (S r) (q r)
          ∃ y : Node I J (m^D), (∀ i, (y i).val = a i) ∧
          ∃ (c : Node I J (m^D) → Cross I J ℂ) (c₀ z : Cross I J K),
            Nonempty (Arithmetic (equationSpace ℂ F) (frameForm (coeff p))
              (physicalJet k U c (gridValue p) y) m
              (receivingJet p mp B c₀ z y =
                Q484.Readout.pureCoordinates k (jetDirection I J K)))

theorem selected_index_close {α : Type} [Fintype α] [DecidableEq α]
    {e : α} {w : α → ℂ} {G : Set (α → ℤ)} {k l b d r j q : ℕ} {S : Finset ℕ}
    (hb : 0 < b) (hr : 1 ≤ r) (s : DenseSelectedAt e w G k l b d r j q S) :
    let F := stageSystem w G d (level b d) (cutoff b) r j
    let m := Q484.Main.sampledIndex F S q
    Q484.Main.stageSize d (level b d r) j ≤ m ∧ prevBits b r j ≤ m^3 ∧
      ∃ v ∈ equationSpace ℂ F, ‖w-v‖ ≤ ((2:ℝ)^((m/2)^5))⁻¹ := by
  intro F m
  obtain ⟨_,_,_,lo,hi,_⟩ := s.sampling
  have hl : 1 ≤ level b d r := one_le_pow₀ (by decide)
  have hm : 1 ≤ m := hl.trans ((Q484.Main.stageSize_ge d (level b d r) j hl).trans lo)
  have hc : Q484.Scales.count b r j ≤ m := (dense_count_le_stage hb hr s.stage).trans lo
  refine ⟨lo, ((Nat.div_le_self _ r).trans hc).trans (by
    simpa using Nat.pow_le_pow_right hm (show 1 ≤ 3 by decide)), ?_⟩
  letI := FiniteDimensional.proper ℂ (α → ℂ)
  obtain ⟨v,hv,he⟩ := (equationSpace ℂ F).closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,(equationSpace ℂ F).zero_mem⟩ w
  refine ⟨v,hv,?_⟩
  rw [← dist_eq_norm, ← he]
  apply s.close.trans
  apply inv_anti₀ (by positivity)
  have half : m/2 ≤ Q484.Main.stageSize d (level b d r) j := by
    change m ≤ 2 * Q484.Main.stageSize d (level b d r) j at hi
    omega
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left half 5)

theorem physical_of_curveScale (e₀ : ℤ) (mp : MarkIndex I J → K)
    (B : Matrix (Fin 2) (Fin 2) K) (U V : Matrix (Fin 2) (Fin 2) ℂ) (x : Col I J → ℂ)
    (he : U.det = V.det) (hu : U.det ≠ 0)
    (hx : ∀ t, pureColumn t → x t = unmarkedColumns V U t)
    (data : CurveScaleInput e₀ mp B U x) : PhysicalByDegree mp B U := by
  apply physical_of_curveTests (fun a : J => a.val.1) (fun a => a.val.2) e₀ mp B U V x he hu hx

  intro p a ha R T
  obtain ⟨e,G,k₀,l,b,δ,P,hw,hG,hz,hk,hl,hb,hδ,hδ1,hP,models⟩ := data p a ha
  obtain ⟨j,q,ht,hd,sel⟩ := dense_selected_sequence e _ hw G hG hz hk hl rfl hb hδ P hP
  obtain ⟨Q,S,tail,selQ,primes,nz,dvd,hwTop,lower⟩ := curve_pool_tail hb sel (by
    filter_upwards [hP,sel] with r hp hs
    exact (hp _ hs.stage).1)
  letI := primes
  letI := nz
  obtain ⟨⟨C⟩,D,arith⟩ := models j Q S ht hd selQ
    (tail.mono fun _ h => h.2) hwTop lower dvd
  have tests := C.tests selQ R T rfl hδ hδ1 (by
    filter_upwards [hP,sel,tail] with r hp hs he
    rw [he.2]
    exact hp _ hs.stage) hb
  refine ⟨D,1,?_⟩
  intro hneg
  let F := fun r => stageSystem (tensorPower (2 * degreeBound p) x) G
    (Fintype.card (FrameWord I J (2 * degreeBound p)))
    (level b (Fintype.card (FrameWord I J (2 * degreeBound p)))) (cutoff b) r (j r)
  let m := fun r => Q484.Main.sampledIndex (F r) (S r) (Q r)
  have htop : Tendsto m atTop atTop := by
    apply tendsto_atTop_mono' atTop _ ht
    filter_upwards [selQ] with r hs
    exact hs.sampling.2.2.2.1
  obtain ⟨r,hsel,har,htest,hr,hno⟩ :=
    (selQ.and (arith.and (tests.and ((eventually_ge_atTop 1).and (htop.eventually hneg))))).exists
  obtain ⟨_,hbits,v,hv,herr⟩ := selected_index_close hb hr hsel
  obtain ⟨y,hy,c,c₀,z,hari⟩ := har
  obtain ⟨U',hs,hcard,hact⟩ := htest
  exact hno ⟨(m r)^D,le_rfl,y,hy,F r,U',prevBits b r (j r),v,c,c₀,z,hsel.rows,
    by simpa only [one_mul] using hbits,hs,hcard,hact,hv,herr,hari⟩

end Q484.JointCrystal

