import Q473Plus.ResidueImages

namespace Q473Plus
variable {G Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]

theorem residue_extension {H : Subgroup G} (ρ : Γ →* H)
    (surj : Function.Surjective ρ) (cont : Continuous ρ)
    (U : Subgroup Γ) (closed : IsClosed (U : Set Γ)) (pos : 0 < U.index) :
    IsOpen ((U.map ρ) : Set H) ∧ 0 < (U.map ρ).index ∧ (U.map ρ).index ≤ U.index := by
  have divides := U.index_map_dvd surj
  have hp := Nat.pos_of_dvd_of_pos divides pos
  letI : (U.map ρ).FiniteIndex := ⟨hp.ne'⟩
  have hc : IsClosed ((U.map ρ) : Set H) := (closed.isCompact.image cont).isClosed
  exact ⟨(U.map ρ).isOpen_of_isClosed_of_finiteIndex hc, hp, Nat.le_of_dvd pos divides⟩

end Q473Plus
