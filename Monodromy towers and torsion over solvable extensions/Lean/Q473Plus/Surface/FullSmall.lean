import Q473Plus.Surface.OperatorSmall

namespace Q473Plus.Surface
open Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem full_op_small (P : Set (SurfaceEnd p)) (nbhd : P ∈ 𝓝 (0 : SurfaceEnd p)) :
    ∀ᶠ j : ℕ in atTop, ∀ N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]),
      rationalOperator p (Matrix.toLin'.symm ((p : ℤ_[p])^j • N)) ∈ P := by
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

  intro N
  rw [map_smul, map_smul]
  exact hs (incl (show ((p : ℤ_[p])^j,rationalOperator p (Matrix.toLin'.symm N)) ∈ u ×ˢ v from
    ⟨hj,hv ⟨_,Submodule.mem_top,rfl⟩⟩))

end Q473Plus.Surface
