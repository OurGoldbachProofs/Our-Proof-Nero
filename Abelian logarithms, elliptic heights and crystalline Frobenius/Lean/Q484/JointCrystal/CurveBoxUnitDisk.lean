import Q484.Mixed.FiniteLocal
import Q484.Mixed.GoodExpDisk
import Q484.Mixed.InverseExp

namespace Q484.JointCrystal
open Filter Topology NormedSpace Q484.Mixed
set_option maxHeartbeats 2400000

variable {I J K V : Type} [Fintype I] [Fintype J]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [hp : Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K]
    [NormedAddCommGroup V] [space : NormedSpace ℚ_[p] V]

include space in
theorem curveBoxVectorDisk (x : I → V) {U : Set V} (hU : U ∈ 𝓝 (0 : V)) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, d ∣ n → ∀ i, n • x i ∈ U := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
  have h (i : I) : ∀ᶠ k : ℕ in atTop, ‖(p : ℚ_[p]) ^ k • x i‖ < ε := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (Padic.norm_p_lt_one (p := p))).smul_const (x i)
    exact ht.norm.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨k,hk⟩ := (eventually_all.mpr h).exists
  refine ⟨p^k,pow_pos hp.out.pos _,?_⟩
  rintro n ⟨l,rfl⟩ i
  apply hsub
  rw [Metric.mem_ball,dist_zero_right,mul_comm,mul_smul,
    ← Nat.cast_smul_eq_nsmul ℚ_[p] l, ← Nat.cast_smul_eq_nsmul ℚ_[p] (p^k),Nat.cast_pow,
    norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one ℚ_[p] l)).trans_lt (hk i)

include alg space in
theorem curveBoxUnitDisk (u : J → K)
    (ha : ∀ j, IsIntegral ℚ_[p] (u j)) (hu : ∀ j, ‖u j‖ = 1)
    (x : I → V) {U : Set V} (hU : U ∈ 𝓝 (0 : V))
    {W : Set K} (hW : W ∈ 𝓝 (0 : K)) :
    ∃! g : J → K, ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, d ∣ n →
      (∀ i, n • x i ∈ U) ∧ ∀ j, n • g j ∈ W ∧ u j ^ n = exp (n • g j) := by
  obtain ⟨S,hS,hi,ho⟩ := padic_exp_local_inverse p K
  obtain ⟨D,_,sub,hD,_,_,ε,hε,hs⟩ := good_exp_disk (padic_exp_radius_pos p K)
    (padic_exp_continuousAt p K) hS hi ho hW
  obtain ⟨a,ha₀,ha'⟩ := curveBoxVectorDisk p x hU
  obtain ⟨d,hd,had,hclose⟩ := finite_local_unit_power ℚ_[p] u ha hu a ha₀ ε hε
  choose y hy using fun j => hs _ (hclose j)
  let g := fun j => (y j : K) / (d : K)
  have hg : ∀ n : ℕ, d ∣ n → ∀ j, n • g j ∈ W ∧ u j ^ n = exp (n • g j) := by
    rintro n ⟨k,rfl⟩ j
    have he : (d*k) • g j = ((k • y j : D) : K) := by
      rw [mul_comm,mul_smul]
      have hd' : d • g j = (y j : K) := by
        rw [nsmul_eq_mul]
        exact mul_div_cancel₀ _ (by exact_mod_cast hd.ne')
      rw [hd']
      exact (map_nsmul D.subtype k (y j)).symm
    rw [he,pow_mul,← hy j,← Units.val_pow_eq_pow_val,diskExp_pow]
    exact ⟨sub (k • y j : D).property,rfl⟩
  refine ⟨g,⟨d,hd,fun n hn => ⟨ha' n (had.trans hn),hg n hn⟩⟩,?_⟩
  rintro f ⟨e,he,hf⟩
  obtain ⟨b,hb,hb'⟩ := curveBoxVectorDisk p g hS
  obtain ⟨c,hc,hc'⟩ := curveBoxVectorDisk p f hS
  let n := (d*e)*(b*c)
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos hd he) (Nat.mul_pos hb hc)
  have nd : d ∣ n := (dvd_mul_right d e).trans (dvd_mul_right _ _)
  have ne : e ∣ n := (dvd_mul_left e d).trans (dvd_mul_right _ _)
  have nb : b ∣ n := (dvd_mul_right b c).trans (dvd_mul_left _ _)
  have nc : c ∣ n := (dvd_mul_left c b).trans (dvd_mul_left _ _)
  funext j
  have eq := hi (hc' n nc j) (hb' n nb j) (((hf n ne).2 j).2.symm.trans (hg n nd j).2)
  rw [nsmul_eq_mul,nsmul_eq_mul] at eq
  exact mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n : K) ≠ 0) eq

/-- Logarithm of an algebraic local unit, characterized by the exponential on multiples. -/
noncomputable def curveBoxUnitLog (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (u : K) (ha : IsIntegral ℚ_[p] u) (hu : ‖u‖ = 1) : K :=
  (curveBoxUnitDisk p (fun _ : Unit => u) (fun _ => ha) (fun _ => hu)
    (fun _ : Unit => (0 : K)) univ_mem univ_mem).exists.choose ()

include alg space in
theorem curveBoxUnitLogDisk (u : J → K)
    (ha : ∀ j, IsIntegral ℚ_[p] (u j)) (hu : ∀ j, ‖u j‖ = 1)
    (x : I → V) {U : Set V} (hU : U ∈ 𝓝 (0 : V))
    {W : Set K} (hW : W ∈ 𝓝 (0 : K)) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, d ∣ n →
      (∀ i, n • x i ∈ U) ∧ ∀ j,
        let g := curveBoxUnitLog p (u j) (ha j) (hu j)
        n • g ∈ W ∧ u j ^ n = exp (n • g) := by
  obtain ⟨g,⟨d,hd,hg⟩,_⟩ := curveBoxUnitDisk p u ha hu x hU hW
  refine ⟨d,hd,fun n hn => ⟨(hg n hn).1,?_⟩⟩
  intro j
  have H := curveBoxUnitDisk p (fun _ : Unit => u j) (fun _ => ha j) (fun _ => hu j)
    (fun _ : Unit => (0 : K)) univ_mem univ_mem
  have eq : (fun _ : Unit => g j) = H.exists.choose := by
    apply H.unique _ H.exists.choose_spec
    exact ⟨d,hd,fun m hm => ⟨fun _ => Set.mem_univ _,fun _ =>
      ⟨Set.mem_univ _,((hg m hm).2 j).2⟩⟩⟩
  have he : g j = curveBoxUnitLog p (u j) (ha j) (hu j) := congrFun eq ()
  simpa only [← he] using (hg n hn).2 j

end Q484.JointCrystal

