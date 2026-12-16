import Q484.Signed.SigmaUpperLog
import Q484.Mixed.ExpClosure

namespace Q484.Signed
open Q484.Mixed Q484.Height Filter Topology NormedSpace
open scoped Classical

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]

open Polynomial in
theorem cm_local_norm_power {x : K} (hx : x ≠ 0) (ha : IsAlgebraic ℚ_[p] x) :
    ∃ e : ℕ, 0 < e ∧ ∃ v : ℤ, ‖x‖ ^ e = ‖(p : K)‖ ^ v := by
  obtain ⟨f,hne,hf⟩ := ha
  let y := fun i => algebraMap ℚ_[p] K (f.coeff i) * x^i
  have hs : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty,Ne,support_eq_empty]
    exact hne
  have hsum : ∑ i ∈ f.support, y i = 0 := by
    rw [aeval_def,Polynomial.eval₂_eq_sum,Polynomial.sum_def] at hf
    exact hf
  have nz (i : ℕ) (hi : i ∈ f.support) : y i ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℚ_[p] K).injective).mpr (mem_support_iff.mp hi))
      (pow_ne_zero _ hx)
  obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_equal_norm_of_sum_eq_zero f.support y hs hsum nz
  suffices h : ∀ a ∈ f.support, ∀ b ∈ f.support, a < b → ‖y a‖ = ‖y b‖ →
      ∃ e : ℕ, 0 < e ∧ ∃ v : ℤ, ‖x‖ ^ e = ‖(p : K)‖ ^ v by
    rcases lt_or_gt_of_ne ne with hlt | hgt
    · exact h i hi j hj hlt eq
    · exact h j hj i hi hgt eq.symm
  intro a ha b hb hlt h
  have coeffnorm (k : ℕ) (hk : k ∈ f.support) :
      ‖algebraMap ℚ_[p] K (f.coeff k)‖ = ‖(p : K)‖ ^ (f.coeff k).valuation := by
    rw [norm_algebraMap',← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap',
      Padic.norm_p,inv_zpow,← zpow_neg,Padic.norm_eq_zpow_neg_valuation (mem_support_iff.mp hk)]
  refine ⟨b-a,Nat.sub_pos_of_lt hlt,(f.coeff a).valuation - (f.coeff b).valuation,?_⟩
  have np : ‖(p : K)‖ ≠ 0 := norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  simp only [y,norm_mul,norm_pow,coeffnorm a ha,coeffnorm b hb] at h
  rw [zpow_sub₀ np,eq_div_iff (zpow_ne_zero _ np)]
  apply mul_right_cancel₀ (pow_ne_zero a (norm_ne_zero_iff.mpr hx))
  rw [mul_right_comm,← pow_add,Nat.sub_add_cancel hlt.le,mul_comm,h]

theorem cm_local_power_disk {x : K} (hx : x ≠ 0) (ha : IsAlgebraic ℚ_[p] x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, ‖x^n / (p : K)^z - 1‖ < ε := by
  obtain ⟨e,he,v,hv⟩ := cm_local_norm_power p hx ha
  have hi : IsIntegral ℚ_[p] (x^e / (p : K)^v) := by
    refine (show IsAlgebraic ℚ_[p] (x^e / (p : K)^v) from mem_algebraicClosure_iff.mp ?_).isIntegral
    exact (algebraicClosure ℚ_[p] K).div_mem
      ((algebraicClosure ℚ_[p] K).toSubalgebra.pow_mem (mem_algebraicClosure_iff.mpr ha) e)
      ((algebraicClosure ℚ_[p] K).pow_mem (by simp) v)
  have hu : ‖x^e / (p : K)^v‖ = 1 := by
    rw [norm_div,norm_pow,norm_zpow,hv]
    exact div_self (zpow_ne_zero _ (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)))
  obtain ⟨k,hk,_,h⟩ := finite_local_unit_power ℚ_[p] (fun _ : Unit => x^e / (p : K)^v)
    (fun _ => hi) (fun _ => hu) 1 Nat.one_pos ε hε
  refine ⟨e*k,Nat.mul_pos he hk,v*(k : ℤ),?_⟩
  rw [pow_mul,zpow_mul,zpow_natCast,← div_pow]
  exact h ()

variable [CompleteSpace K]

theorem cm_log_field (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p (RingHom.id K) g)
    (M : IntermediateField ℚ_[p] K) [FiniteDimensional ℚ_[p] M] (x : K) (hx : x ∈ M) :
    bernardiUpperLog g x ∈ M := by
  by_cases nx : x = 0
  · simp [nx,bernardiUpperLog]
  have hsmall : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap']
    exact Padic.norm_p_lt_one
  have ha : IsAlgebraic ℚ_[p] x :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (⟨x,hx⟩ : M)).map M.val).isAlgebraic
  have closed : IsClosed (M.toSubfield : Set K) := by
    have : FiniteDimensional ℚ_[p] M.toSubalgebra.toSubmodule :=
      inferInstanceAs (FiniteDimensional ℚ_[p] M)
    exact M.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  unfold NormalizedLog at hg
  obtain ⟨_,_,_,ho⟩ := padic_exp_local_inverse p K
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp
    (ho _ (inter_mem (Metric.eball_mem_nhds (0 : K) (padic_exp_radius_pos p K)) hg))
  obtain ⟨n,hn,z,hz⟩ := cm_local_power_disk p nx ha ε hε
  obtain ⟨d,⟨hd,hg'⟩,he⟩ := hs (show x^n / (p : K)^z ∈ Metric.ball (1 : K) ε by
    rwa [Metric.mem_ball,dist_eq_norm])
  rw [Metric.mem_eball,edist_zero_right] at hd
  have hmem := mem_closed_subfield_of_exp hp.out hsmall M.toSubfield closed hd
    (by rw [he]; exact M.div_mem (M.toSubalgebra.pow_mem hx n) (M.pow_mem (by simp) z))
  have hval := hg' ((Units.mk0 x nx)^n) z (by
    change ↑((Units.mk0 x nx)^n) = (p : K)^z * exp d
    rw [Units.val_pow_eq_pow_val,Units.val_mk0,he,mul_div_cancel₀ _
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))])
  rw [map_pow] at hval
  have hnlog : n • (g (Units.mk0 x nx)).toAdd = d := congrArg Multiplicative.toAdd hval
  rw [← hnlog,nsmul_eq_mul] at hmem
  have hdiv := M.toSubfield.div_mem hmem (show (n : K) ∈ M.toSubfield by simp)
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at hdiv
  rw [bernardiUpperLog,dite_eq_right nx]
  exact hdiv

end Q484.Signed


