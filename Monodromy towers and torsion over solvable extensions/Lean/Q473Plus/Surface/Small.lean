import Q473Plus.Surface.Field
import Q473Plus.Surface.BracketScale

namespace Q473Plus.Surface
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]

theorem scaled_eventually (exp : Matrix (Fin 4) (Fin 4) ℤ_[p] → G)
    (cont : ContinuousAt exp 0) (zero : exp 0 = 1)
    (U : Subgroup G) (op : IsOpen (U : Set G)) :
    ∀ᶠ j : ℕ in atTop, ∀ D t c a b : ℤ_[p], ∀ M ∈ scaledF D t c a b p j, exp M ∈ U := by
  have H : exp ⁻¹' (U : Set G) ∈ 𝓝 0 := cont (op.mem_nhds (by rw [zero]; exact U.one_mem))
  obtain ⟨s,hs,os,h0⟩ := mem_nhds_iff.mp H
  let m : ℤ_[p] × Matrix (Fin 4) (Fin 4) ℤ_[p] → Matrix (Fin 4) (Fin 4) ℤ_[p] :=
    fun z => z.1 • z.2
  have cm : Continuous m := continuous_fst.smul continuous_snd
  have sub : ({0} : Set ℤ_[p]) ×ˢ Set.univ ⊆ m ⁻¹' s := by
    rintro ⟨x,y⟩ ⟨hx,_⟩
    change x = 0 at hx
    change x • y ∈ s
    rw [hx,zero_smul]
    exact h0
  have compact : IsCompact (Set.univ : Set (Matrix (Fin 4) (Fin 4) ℤ_[p])) := by
    exact Submodule.isCompact_of_fg (IsNoetherian.noetherian
      (⊤ : Submodule ℤ_[p] (Matrix (Fin 4) (Fin 4) ℤ_[p])))
  obtain ⟨u,v,ou,_,hu,hv,incl⟩ := generalized_tube_lemma isCompact_singleton
    compact (os.preimage cm) sub
  have lt : ‖(p : ℤ_[p])‖ < 1 := by
    change ‖((p : ℤ_[p]) : ℚ_[p])‖ < 1
    simpa using (Padic.norm_p_lt_one (p := p))
  have lim := tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt
  filter_upwards [lim.eventually (ou.mem_nhds (hu (Set.mem_singleton _)))] with j hj
  rintro D t c a b _ ⟨M,_,rfl⟩
  exact hs (incl (show ((p : ℤ_[p])^j,M) ∈ u ×ˢ v from ⟨hj,hv (Set.mem_univ _)⟩))

end Q473Plus.Surface

