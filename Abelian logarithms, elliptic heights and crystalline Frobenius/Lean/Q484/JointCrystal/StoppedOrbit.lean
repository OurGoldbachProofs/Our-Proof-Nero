import Q484.JointCrystal.ResetMarks
import Q484.JointCrystal.Section
import Q484.JointCrystal.HalfRate
import Q484.JointCrystal.OrbitCost
import Q484.JointCrystal.ModularFamily

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Real
noncomputable section
variable {ι κ : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)] {k N : ℕ}

omit [DecidableEq (Col ι κ)] in
theorem projectMarks_bound : ‖projectMarks ι κ k‖ ≤ 1 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro w
  change ‖if pureWord w then (0:ℂ) else x w‖ ≤ ‖x‖
  split
  · simp
  · exact norm_le_pi_norm x w

def gridReset (k : ℕ) (i j : κ → ι) (e : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (a : Node ι κ N) :=
  resetOp k i j e (rawFrame U (fiveShears (shearAt a)) 0)
    (rawFrame U (fiveShears (shearAt a)) (markAt a))

set_option maxHeartbeats 800000 in
theorem stoppedOrbit (ι κ : Type) [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
    (k : ℕ) (s : Finset (Fin 5 → ℤ)) :
    ∃ c d : ℕ, ∀ {N : ℕ} (i j : κ → ι) (e : ℂ)
      (U V : Matrix (Fin 2) (Fin 2) ℂ) (x : Col ι κ → ℂ) (v : FrameTensor ι κ k)
      (F : Set (FrameWord ι κ k → ℤ)) (S : Finset ℕ) (b m : ℕ),
      U.det = V.det → V.det ≠ 0 →
      (∀ t, pureColumn t → x t = unmarkedColumns V U t) →
      v ∈ equationSpace ℂ F →
      (∀ f ∈ F, ∀ t, (f t).natAbs ≤ 2^b) →
      (∀ p ∈ S, Nat.Prime p) →
      (∀ p ∈ S, ∀ [Fact p.Prime], ∀ a ∈ s, pureLift F p a) →
      c*b+d < S.card → marksStable i j e (equationSpace ℂ F) →
      4096 ≤ m → sectionCost (Fintype.card (FrameWord ι κ k)) b ≤ exp ((m:ℝ)^4) →
      ‖resetOp k i j e x (unmarkedColumns V U)‖ ≤ exp ((m:ℝ)^4) →
      (∀ a : Node ι κ N, ‖gridReset k i j e U a‖ ≤ exp ((m:ℝ)^4)) →
      (∀ a : Node ι κ N, ‖tensorCLM k (pureColMatrix (ι := ι) (κ := κ)
        (U * fiveShears (shearAt a) * V⁻¹))‖ ≤ exp ((m:ℝ)^4)) →
      ‖tensorPower k x - v‖ ≤ ((2:ℝ)^((m/2)^5))⁻¹ →
      Nonempty (Orbit (FrameTensor ι κ k) s U (equationSpace ℂ F)
        (fun _ : Node ι κ N => exp (-(6*(m:ℝ)+3+((m^4:ℕ):ℝ))))) := by
  obtain ⟨c,d,hmod⟩ := modular_family ι κ (FrameTensor ι κ k) k s
  refine ⟨c,d,?_⟩
  intro N i j e U V x v F S b m he hv hx hw hf hp hact hcard hs hm hsec hl hg ht hdist
  obtain ⟨T⟩ := hmod F b (projectMarks ι κ k) S ker_projectMarks hf hp hact hcard
  obtain ⟨R,hr,hR⟩ := markSection F b hf
  have hu : U.det ≠ 0 := by rwa [he]
  have hsc : x .scalar ≠ 0 := by
    rw [hx .scalar trivial]
    exact hu
  have rem := resetOp_power (k := k) i j e x (unmarkedColumns V U) hsc hx
  refine ⟨⟨V,projectMarks ι κ k,R,resetOp k i j e x (unmarkedColumns V U),
    gridReset k i j e U,tensorPower k x,v,T,hR,reset_stable i j e _ hs _ _,
    fun a => reset_stable i j e _ hs _ _,he,hv,rem,?_,restore_grid i j e U hu,hw,?_⟩⟩
  · rw [rem]
    have hmem := unmarked_pure (ι := ι) (κ := κ) (k := k) V U
    rw [← ker_projectMarks, LinearMap.mem_ker] at hmem
    exact hmem
  · intro a
    apply orbit_cost m _ _ (orbit_rate_half m hm) _ _ _ _ _ _ _ (hg a) (ht a) (hr.trans hsec)
      (projectMarks_bound.trans (one_le_exp (by positivity))) hl
    rw [exp_neg, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)]
    exact hdist

end
end Q484.JointCrystal



