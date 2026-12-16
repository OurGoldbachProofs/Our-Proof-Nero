import Q484.Smooth.FourierApprox
import Q484.Smooth.FourierRegister

namespace Q484.Smooth
open Q484.Arch Q484.FourierCut Matrix
variable {d L J N H m bad b : ℕ} {K : ℝ}

theorem fourierApprox_pow_bound {I Y : Type} [DecidableEq I]
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (idx : Y ≃ I × ↥S) (p : Equiv.Perm I) (point : I → Fin d → ℝ)
    (c : (Fin d → ℤ) → ℂ) (v : Fin d → Fin d → ℂ)
    (hK : 0 ≤ K) (hv : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K) (y x : Y) :
    ‖shiftedJet S idx p (gridFourier L (fun a u => c u * realPhase (point a) u)
      (complexSymbol v axisFrequency)) y x‖ ≤
      (∑ u ∈ retainedModes d L, ‖c u‖) * (1 + K * L)^J := by
  rw [shiftedJet, Matrix.of_apply]
  split
  · unfold gridFourier
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
    rw [norm_mul, norm_mul, norm_realPhase, mul_one]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    let a := (idx y).2.val - (idx x).2.val
    have ha : ∑ i, a i ≤ J :=
      (Finset.sum_le_sum fun i _ => Nat.sub_le ((idx y).2.val i) ((idx x).2.val i)).trans
        (hj _ (idx y).2.property)
    refine le_trans ?_ (pow_le_pow_right₀ (by exact le_add_of_nonneg_right (mul_nonneg hK (Nat.cast_nonneg L)) :
      (1 : ℝ) ≤ 1 + K * L) ha)
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hs : ‖complexSymbol v axisFrequency u i‖ ≤ 1 + K * L :=
      (norm_complexSymbol hv u i).trans ((mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (retained_radius.mp hu)) hK).trans (le_add_of_nonneg_left zero_le_one))
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hs (a i))
    exact div_le_self (by positivity)
      (by exact_mod_cast (show 1 ≤ (a i).factorial from Nat.factorial_pos _))
  · rw [norm_zero]
    positivity

variable {G F : Type} [Group G] [Fintype G] [DecidableEq G] [Field F] [NeZero N]
set_option maxHeartbeats 1200000 in
theorem fourierSingle {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (τ : F →+* ℂ) (χ : G → G →* Fˣ) (q : G → Fin d → ZMod N)
    (hq : Function.Bijective q) (M : Matrix (Fin d) (Fin d) ℂ)
    (x : G → Fin d → Fin N) (v : Fin d → Fin d → ℂ)
    (hphase : ∀ g (u : Fin d → ℤ), realPhase (gridPoint (x g)) u =
      τ (globalShiftChar χ q hq (fun i => (u i : ZMod N)) g : F))
    (hsymbol : ∀ u : Fin d → ℤ, complexSymbol v axisFrequency u =
      M *ᵥ (fun i => (u i : ℂ)))
    (hK : 0 ≤ K) (hv : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K)
    (hm : L ≤ m^2) (badSet : Finset G) (hbad : badSet.card ≤ bad)
    (a : G → (Fin d → ℕ) → F) (f : (Fin d → ℂ) → ℂ) (hr : retainedJets Ω η L H b J v f)
    (hpoint : ∀ g ∉ badSet, 3 * η ≤ Metric.infDist (gridPoint (x g)) Ωᶜ)
    (hjet : ∀ g ∉ badSet, ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J →
      τ (a g k) = holoMultiDeriv v k f (fun j => (gridPoint (x g) j : ℂ)) / ∏ i, ((k i).factorial : ℂ)) :
    ∃ c : (Fin d → ℤ) → ℂ,
      (∑ u ∈ retainedModes d L, ‖c u‖) ≤ (2 * (m : ℝ)^2 + 1)^d * 2^H ∧
      (∀ i j, ‖fourierRegister τ J χ q hq M L c i j‖ ≤
        ((2 * (m : ℝ)^2 + 1)^d * 2^H) * (1 + K * L)^J) ∧
      ∃ D E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
        (shiftedJet (jetIndices d J) (globalJetOrder G d J) (Equiv.refl G) a).map τ =
          fourierRegister τ J χ q hq M L c + D + E ∧
        D.rank ≤ bad * (jetIndices d J).card ∧ ∀ i j, ‖E i j‖ ≤ (1 / 2 : ℝ)^b := by
  have hj : ∀ k ∈ jetIndices d J, (∑ i, k i) ≤ J :=
    fun k hk => ((mem_jetIndices d J k).mp hk).le
  obtain ⟨c,hc,D,E,he,hd,hε,_⟩ := fourierApprox_retained (jetIndices d J) hj
    (globalJetOrder G d J) (Equiv.refl G) badSet hbad τ a (fun g => gridPoint (x g))
    v f hr hpoint hjet (fourierApprox_symbol hK hv)
  have hmass := retained_mass hm c hc
  refine ⟨c,hmass,?_ ,D,E,?_,hd,hε⟩
  · intro i j
    rw [fourierRegister_eq τ J χ q hq M L c x v hphase hsymbol]
    exact (fourierApprox_pow_bound (L := L) _ hj (globalJetOrder G d J) (Equiv.refl G)
      (fun g => gridPoint (x g)) c v hK hv i j).trans (mul_le_mul_of_nonneg_right hmass (by positivity))
  · rw [fourierRegister_eq τ J χ q hq M L c x v hphase hsymbol]
    exact he

end Q484.Smooth

