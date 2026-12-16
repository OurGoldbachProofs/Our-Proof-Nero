import Q484.General.DenseSelection
import Q484.JointCrystal.StoppedComparison

namespace Q484.JointCrystal
open Q484.Crystal Q484.Criterion Q484.General Q484.Scales Q484.Stopping MvPolynomial Filter
variable {ι κ K : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
  [Field K] [CharZero K]

theorem dense_stage_close {J : Type} [Fintype J] [DecidableEq J] {e : J} {x : J → ℂ}
    {G : Set (J → ℤ)} {k p b d r j q m : ℕ} {pool : Finset ℕ}
    (s : DenseSelectedAt e x G k p b d r j q pool)
    (hm : 0 < m) (lo : prevBits b r j ≤ m^3)
    (hi : m ≤ Q484.Main.stageSize d (level b d r) j) :
    let F := stageSystem x G d (level b d) (cutoff b) r j
    (∀ f ∈ F, ∀ i, (f i).natAbs ≤ 2^prevBits b r j) ∧
    prevBits b r j ≤ m^3 ∧
    ∃ v ∈ equationSpace ℂ F, ‖x-v‖ ≤ ((2:ℝ)^((m/2)^5))⁻¹ := by
  intro F
  have hlt := (Nat.div_lt_self hm (by decide : 1 < 2)).trans_le hi
  have hnear : Metric.infDist x (equationSpace ℂ F : Set _) < ((2:ℝ)^((m/2)^5))⁻¹ := by
    refine s.close.trans_lt ?_
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (pow_lt_pow_right₀ (by norm_num) (Nat.pow_lt_pow_left hlt (by decide)))
  obtain ⟨v,hv,he⟩ := (Metric.infDist_lt_iff ⟨0,(equationSpace ℂ F).zero_mem⟩).mp hnear
  exact ⟨s.rows,lo,v,hv,by rw [dist_eq_norm] at he; exact he.le⟩

set_option maxHeartbeats 1200000 in
theorem stoppedComparison_of_dense
    (action : ∀ k : ℕ, Set (FrameWord ι κ k → ℤ) → Finset ℕ → Prop)
    (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (x : Col ι κ → ℂ)
    (data : ∀ (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
      (a : MarkIndex ι κ ⊕ Fin 5 → ℕ), anchorValue p a ≠ 0 →
      ∀ R T : ℕ, let w := tensorPower (2 * degreeBound p) x
      ∃ (e : FrameWord ι κ (2 * degreeBound p)) (G : Set (FrameWord ι κ (2 * degreeBound p) → ℤ))
        (k l b d D : ℕ) (j q m : ℕ → ℕ) (pool : ℕ → Finset ℕ),
        Tendsto m atTop atTop ∧
        (∀ᶠ r in atTop, DenseSelectedAt e w G k l b d r (j r) (q r) (pool r)) ∧
        (∀ᶠ r in atTop, prevBits b r (j r) ≤ (m r)^3 ∧
          m r ≤ Q484.Main.stageSize d (level b d r) (j r)) ∧
        ∀ᶠ r in atTop,
          let F := stageSystem w G d (level b d) (cutoff b) r (j r)
          ∃ N ≤ (m r)^D, ∃ y : Node ι κ N, (∀ i, (y i).val = a i) ∧
          ∃ (S : Finset ℕ) (c : Node ι κ N → Cross ι κ ℂ) (c₀ z : Cross ι κ K),
            (∀ t ∈ S, Nat.Prime t) ∧ R*prevBits b r (j r)+T < S.card ∧ action _ F S ∧
            Nonempty (Arithmetic (equationSpace ℂ F) (frameForm (coeff p))
              (physicalJet (2 * degreeBound p) U c (gridValue p) y) (m r)
              (receivingJet p mp B c₀ z y =
                Q484.Readout.pureCoordinates (2 * degreeBound p) (jetDirection ι κ K)))) :
    StoppedComparison action mp B U x := by
  intro p a ha R T
  obtain ⟨e,G,k,l,b,d,D,j,q,m,pool,ht,sel,scale,localData⟩ := data p a ha R T
  refine ⟨D,1,?_⟩
  intro hneg
  obtain ⟨r,s,⟨lo,hi⟩,hdata,hm,hno⟩ :=
    (sel.and (scale.and (localData.and ((ht.eventually (eventually_ge_atTop 1)).and
      (ht.eventually hneg))))).exists
  obtain ⟨hf,hl,v,hv,he⟩ := dense_stage_close s hm lo hi
  obtain ⟨N,hN,y,hy,S,c,c₀,z,hp,hcard,hact,har⟩ := hdata
  exact hno ⟨N,hN,y,hy,_,S,_,v,c,c₀,z,hf,by simpa only [one_mul] using hl,
    hp,hcard,hact,hv,he,har⟩

end Q484.JointCrystal
namespace Q484.JointCrystal
open Q484.Scales Filter

theorem dense_stage_scales {b d : ℕ} (hb : 0 < b) (j : ℕ → ℕ)
    (hj : ∀ᶠ r in atTop, j r < d) :
    Tendsto (fun r => Q484.Scales.count b r (j r)) atTop atTop ∧
    ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, Q484.Scales.count b r (j r) ≤ m →
      m ≤ Q484.Main.stageSize d (level b d r) (j r) →
      prevBits b r (j r) ≤ m^3 ∧ m ≤ Q484.Main.stageSize d (level b d r) (j r) := by
  have hcount : ∀ᶠ r : ℕ in atTop, r ≤ Q484.Scales.count b r (j r) := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    simpa [Q484.Scales.count] using Nat.pow_le_pow_right hr (show 1 ≤ step b (j r) from step_pos hb _)
  refine ⟨tendsto_atTop_mono' atTop hcount tendsto_id, ?_⟩
  filter_upwards [hcount, eventually_ge_atTop 1,hj] with r hc hr _
  intro m hlo hhi
  exact ⟨((Nat.div_le_self _ r).trans hlo).trans (by
    simpa using Nat.pow_le_pow_right (hr.trans (hc.trans hlo)) (show 1 ≤ 3 by decide)), hhi⟩

theorem dense_count_le_stage {b d r j : ℕ} (hb : 0 < b) (hr : 1 ≤ r) (hj : j < d) :
    Q484.Scales.count b r j ≤ Q484.Main.stageSize d (level b d r) j := by
  have hs : step b j ≤ cap b d := (Nat.le_mul_of_pos_left _ (show 0 < 8*b by omega)).trans
    (cap_gt hb hj.le).le
  have hl : Q484.Scales.count b r j ≤ level b d r :=
    (Nat.pow_le_pow_right hr hs).trans (Nat.lt_two_pow_self (n := r^cap b d)).le
  exact hl.trans (Q484.Main.stageSize_ge _ _ _ (one_le_pow₀ (by decide)))

end Q484.JointCrystal

