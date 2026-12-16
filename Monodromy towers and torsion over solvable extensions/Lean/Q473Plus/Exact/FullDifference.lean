import Q473Plus.Exact.Split
import Q473Plus.Exact.Restriction

namespace Q473Plus.Exact

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (ρ : G →* Module.End K V)

theorem differenceStable (H : Subgroup G) [norm : H.Normal] (W : Submodule K V)
    (st : stableUnder ρ ⊤ W) : stableUnder ρ ⊤ (differencesOn ρ W H) := by
  intro g _
  rw [Submodule.map_le_iff_le_comap]
  apply (differencesOn_le ρ W _ H).mpr
  intro h hh x hx
  have mem : ρ g x ∈ W := st g trivial ⟨x,hx,rfl⟩
  have hc : g*h*g⁻¹ ∈ H := norm.conj_mem h hh g
  have hd := (differencesOn_le ρ W (differencesOn ρ W H) H).mp le_rfl
    (g*h*g⁻¹) hc (ρ g x) mem
  rw [Submodule.mem_comap,map_sub]
  have eq : ρ (g*h*g⁻¹) (ρ g x) = ρ g (ρ h x) := by
    change (ρ (g*h*g⁻¹) * ρ g) x = (ρ g * ρ h) x
    rw [← map_mul,← map_mul,mul_assoc,inv_mul_cancel,mul_one]
  rwa [eq] at hd

theorem differenceSimpleFull (H : Subgroup G) [H.Normal] (W : Submodule K V)
    (simple : simpleUnder ρ ⊤ W) (moves : ∃ h ∈ H, ∃ x ∈ W, ρ h x ≠ x) :
    differencesOn ρ W H = W := by
  have le : differencesOn ρ W H ≤ W := (differencesOn_le ρ W W H).mpr
    fun h _ x hx => W.sub_mem (simple.2.1 h trivial ⟨x,hx,rfl⟩) hx
  apply le_antisymm le
  refine simple.2.2 _ le ?_ (differenceStable ρ H W simple.2.1)
  intro eq
  obtain ⟨h,hh,x,hx,ne⟩ := moves
  have hmem := (differencesOn_le ρ W ⊥ H).mp eq.le h hh x hx
  exact ne (sub_eq_zero.mp hmem)

end Q473Plus.Exact

