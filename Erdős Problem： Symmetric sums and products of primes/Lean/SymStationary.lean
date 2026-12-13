import SymStationaryApply
import SymStationaryTight
import SymStationaryEmpirical
import SymStationaryInvariant
import SymStationarySupport
import SymAvoidDef
import SymSieveDef
open MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace SymPrime
theorem sieve_limit (hs : FiniteSieve) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {μ : ProbabilityMeasure Ω} (hμ : Tendsto (fun n => empirical (φ n)) atTop (𝓝 μ)) :
    Sieve (μ : Measure Ω) := by
  intro r hr
  obtain ⟨C,hC,bnd⟩ := hs r hr
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
  intro x t ht
  let S (m : ℕ) := (Finset.univ.pi (fun _ : Fin r => Finset.range m)).image
    (fun n (i : Fin r) => n i (Finset.mem_univ _))
  let A (m : ℕ) := (S m).filter (fun n => StrictMono n ∧ ∀ i, 0 < n i)
  have mem (m : ℕ) (n : Fin r → ℕ) :
      n ∈ A m ↔ (∀ i, n i < m) ∧ StrictMono n ∧ ∀ i, 0 < n i := by
    simp only [A,S,Finset.mem_filter, Finset.mem_image,Finset.mem_pi,Finset.mem_range]
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨a,h,rfl⟩ i
      exact h i (Finset.mem_univ _)
    · exact fun h => ⟨fun i _ => n i,fun i _ => h i,rfl⟩
  let U (m : ℕ) := {ω : Ω | ∃ n ∈ A m, ∀ i, |ω (n i) - x i| < t}
  have mono : Monotone U := by
    intro a b hab ω h
    obtain ⟨n,hn,v⟩ := h
    exact ⟨n,(mem _ _).mpr ⟨fun i => lt_of_lt_of_le (((mem _ _).mp hn).1 i) hab,
      ((mem _ _).mp hn).2⟩,v⟩
  apply le_trans (b := (μ : Measure Ω) (⋃ m, U m))
  · apply measure_mono
    rintro ω ⟨n,h1,h2,h3⟩
    exact Set.mem_iUnion.mpr ⟨Finset.univ.sup n + 1,n,(mem _ _).mpr
      ⟨fun i => Nat.lt_succ_of_le (Finset.le_sup (f:=n) (Finset.mem_univ i)),h1,h2⟩,h3⟩
  rw [mono.measure_iUnion]
  apply iSup_le
  intro m
  have op : IsOpen (U m) := by
    simp only [U,Set.ofPred_exists,Set.ofPred_and]
    apply isOpen_iUnion
    intro n
    apply IsOpen.inter (isOpen_const)
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ op).trans
  apply liminf_le_of_le (by isBoundedDefault)
  intro b hb
  obtain ⟨l,hb',hl,hp⟩ := (hb.and (hφ.eventually ((bnd x t ht (A m)
    (fun n hn => ((mem m n).mp hn).2)).and (eventually_gt_atTop 0)))).exists
  apply hb'.trans
  rw [← ENNReal.ofReal_pow ht.le,← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Measure.real,empirical_apply hp op.measurableSet]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm (C * t^r),← mul_assoc]
  apply le_trans _ hl
  rw [← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro k hk
  split
  · next h =>
    obtain ⟨n,hn,ok⟩ := h
    exact_mod_cast Nat.succ_le_of_lt <| Finset.card_pos.mpr ⟨n,Finset.mem_filter.mpr ⟨hn,ok⟩⟩
  · positivity

theorem stationary (hs : FiniteSieve) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ∃ μ : ProbabilityMeasure Ω, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n => empirical (φ (ψ n))) atTop (𝓝 μ) ∧
      MeasurePreserving (shift 1) (μ : Measure Ω) (μ : Measure Ω) ∧
      (∀ᵐ ω ∂(μ : Measure Ω), ω 0 = 0 ∧ Monotone ω) ∧
      (∀ j : ℤ, Integrable (fun ω : Ω => ω j) (μ : Measure Ω)) ∧ Sieve (μ : Measure Ω) := by
  have bound (f : ℕ → ℕ) (j : ℤ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n,
      (∫⁻ ω, ENNReal.ofReal |ω j| ∂(empirical (f n) : Measure Ω)) ≤ C := by
    obtain ⟨C,hC,b⟩ := empirical_moment j
    exact ⟨C,hC,fun n => b (f n)⟩
  obtain ⟨μ,ψ,hψ,lim⟩ := stationary_subseq _ (bound φ)
  have tend := hφ.comp hψ.tendsto_atTop
  exact ⟨μ,ψ,hψ,lim,stationary_limit tend lim,support_limit tend lim,
    stationary_integrable lim (bound (φ ∘ ψ)),sieve_limit hs tend lim⟩
#print axioms stationary
end SymPrime
