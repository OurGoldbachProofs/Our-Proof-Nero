import Q473Plus.Surface.Realization

namespace Q473Plus.Surface
open Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem op_small (P : Submodule ℤ_[p] (SurfaceEnd p))
    (nbhd : (P : Set (SurfaceEnd p)) ∈ 𝓝 (0 : SurfaceEnd p)) :
    ∀ᶠ j : ℕ in atTop, ∀ D t c a b : ℤ_[p],
      (scaledF D t c a b p j).map (rationalOperator p) ≤ P := by
  letI := surface_continuous_smul p
  let T := (⊤ : Submodule ℤ_[p] (Matrix (Fin 4) (Fin 4) ℤ_[p])).map (rationalOperator p)
  have ct : IsCompact (T : Set (SurfaceEnd p)) :=
    Submodule.isCompact_of_fg ((IsNoetherian.noetherian _).map (rationalOperator p))
  obtain ⟨s,hs,os,h0⟩ := mem_nhds_iff.mp nbhd
  let m := fun z : ℤ_[p] × SurfaceEnd p => z.1 • z.2
  have cm : Continuous m := continuous_fst.smul continuous_snd
  have sub : ({0} : Set ℤ_[p]) ×ˢ (T : Set (SurfaceEnd p)) ⊆ m ⁻¹' s := by
    rintro ⟨x,y⟩ ⟨hx,_⟩
    change x = 0 at hx
    change x • y ∈ s
    rw [hx]
    change (0 : ℚ_[p]) • y ∈ s
    have hz : (0 : ℚ_[p]) • y = (0 : SurfaceEnd p) := by
      apply ContinuousLinearMap.ext
      intro X
      change (0 : ℚ_[p]) • (y X) = (0 : Fin 4 → ℚ_[p])
      exact zero_smul ℚ_[p] (y X)
    rw [hz]
    exact h0
  obtain ⟨u,v,ou,_,hu,hv,incl⟩ := generalized_tube_lemma isCompact_singleton
    ct (os.preimage cm) sub
  have lt : ‖(p : ℤ_[p])‖ < 1 := by
    change ‖((p : ℤ_[p]) : ℚ_[p])‖ < 1
    simpa using (Padic.norm_p_lt_one (p := p))
  have lim := tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt
  filter_upwards [lim.eventually (ou.mem_nhds (hu (Set.mem_singleton _)))] with j hj
  rintro D t c a b _ ⟨_,⟨M,_,rfl⟩,rfl⟩
  change rationalOperator p ((p : ℤ_[p])^j • M) ∈ P
  rw [map_smul]
  exact hs (incl (show ((p : ℤ_[p])^j,rationalOperator p M) ∈ u ×ˢ v from
    ⟨hj,hv ⟨M,Submodule.mem_top,rfl⟩⟩))

end Q473Plus.Surface


