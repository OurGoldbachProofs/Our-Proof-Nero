import Q473Plus.Exact.ConstituentSolvable
namespace Q473Plus.Exact
open Module
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p])) [CompactSpace H]
    (W : Submodule ℚ_[p] (N → ℚ_[p]))

def prosolvableOn : Prop :=
  ∀ (B : Type) [Group B] [Finite B] (f : H →* B), Function.Surjective f →
    IsOpen (f.ker : Set H) →
    (∀ g, (∀ x ∈ W, rationalAction H g x = x) → g ∈ f.ker) → Group.IsSolvable B

theorem prosolvable_iff (hw : stableUnder (rationalAction H) ⊤ W) :
    prosolvableOn H W ↔ W ≤ coreSpace H := by
  constructor
  · intro h
    let K := latticeKernel (constituentAction H W hw) (constituentLattice W) 1
      (constituent_stable H W hw)
    have op : IsOpen (K : Set H) := lattice_open_kernel _ _ _
      (constituent_continuous H W hw) (constituent_open W) (constituent_compact W) 1
    letI : Finite (H ⧸ K) := Subgroup.quotient_finite_of_isOpen K op
    have sol : Group.IsSolvable (H ⧸ K) := by
      apply h _ (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
      · rw [QuotientGroup.ker_mk']; exact op
      · rw [QuotientGroup.ker_mk']
        intro g hg x hx
        have e : constituentAction H W hw g x = x := Subtype.ext (hg x.val x.property)
        exact ⟨0,(constituentLattice W).zero_mem,by rw [e,sub_self,smul_zero]⟩
    exact fun x hx g hg => (constituent_solvable H W hw).mpr sol g hg x hx
  · intro sub B _ _ f sur op kill
    exact (coreKillsQuotient f sur op).mp fun g hg => kill g fun x hx => sub hx g hg

theorem largest_prosolvable :
    IsGreatest {W | stableUnder (rationalAction H) ⊤ W ∧ prosolvableOn H W} (coreSpace H) :=
  ⟨⟨core_stable H,(prosolvable_iff H _ (core_stable H)).mpr le_rfl⟩,
    fun W hw => (prosolvable_iff H W hw.1).mp hw.2⟩
end Q473Plus.Exact
