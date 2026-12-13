import SymBoth
import SymDensityPositive
import SymAvoidLocal
open MeasureTheory Filter Topology
open scoped Classical
namespace SymPrime

theorem lift_density (noBias : NoBias) {R : Set ℕ} (hr : Bohr R)
    {s : Set ℕ} (lift : ∀ ω, bothSigns R ω → localEvent s ω) :
    density s 1 := by
  apply density_of_blocks
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra h
  have fail : ∀ N : ℕ, ∃ k ≥ N, ε ≤ dist (proportion s k) 1 := by
    intro N
    by_contra! hn
    exact h (eventually_atTop.mpr ⟨N,hn⟩)
  choose φ ge poor using fail
  have top : Tendsto φ atTop atTop := tendsto_atTop_mono ge tendsto_id
  obtain ⟨μ,ψ,inc,conv,inv,mon,mom,sieve⟩ := stationary finite_sieve top
  have total := both_ae noBias inv mon (mom 1) sieve hr
  have good := local_proportion (s:=s) (top.comp inc.tendsto_atTop) conv
    (total.mono lift)
  obtain ⟨n,nn⟩ := (Metric.tendsto_nhds.mp good ε hε).exists
  exact (poor (ψ n)).not_gt nn
#print axioms lift_density
end SymPrime
