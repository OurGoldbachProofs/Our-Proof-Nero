import Q484.Stopping.ReductionRank
import Q484.Stopping.EventIndex
import Q484.Stopping.SamplingSubgroup
import Q484.Main.StageLattice

namespace Q484.Stopping
open Q484.Main
open scoped Classical
variable {κ : Type} [Fintype κ] (e : κ) (pool : Finset ℕ)
    [∀ p : ↥pool, Fact p.val.Prime] {N q : ℕ}
    (hqN : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N) (F : Set (κ → ℤ))

theorem actual_index (C : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val F) (C l))
    (p : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hnp : p ∉ pool) (hnq : q ∉ pool) :
    (samplingSubgroup e pool hqN hd C).index =
        q * (∏ l ∈ pool, l) ^ Module.finrank ℤ (integralSolutions F) ∧
      ¬ p ∣ q * (∏ l ∈ pool, l) ^ Module.finrank ℤ (integralSolutions F) :=
  samplingSubgroup_index e pool hqN hd C _ hc _
    (fun l => reductionRank l.val F (integralSolutions F) (integralSolutions_iff F))
    p hp hq hpq hnp hnq

def reduceIntegral (N : ℕ) : (κ → ℤ) →+ (κ → ZMod N) where
  toFun x i := x i
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp

theorem reduceIntegral_mem (l : ↥pool) (v : κ → ZMod N)
    (hv : v ∈ (integralSolutions F).toAddSubgroup.map (reduceIntegral N)) :
    residueMap κ (hd l) v ∈ reducedEquationLattice l.val F := by
  obtain ⟨u,hu,rfl⟩ := hv
  exact ⟨u,hu,(residueMap_cast κ (hd l) u).symm⟩

theorem actual_event_index [NeZero N] {G : Type} [Group G]
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) (κ → ZMod p.val))
    (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (ρ : ∀ p : ↥pool, G →* ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val)))
    (r : ℕ) (g : G) (z : ∀ p : ↥pool, B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)
    (he : complementEvent (fun p : ↥pool => reducedEquationLattice p.val F) B h ρ r g z)
    (γ : (κ → ZMod N) ≃+ (κ → ZMod N))
    (hγ : ∀ p v, residueMap κ (hd p) (γ v) = ρ p g (residueMap κ (hd p) v))
    (y : ℕ) (hy : 0 < y) (hp : ∀ p ∈ pool, y ≤ p) :
    y ^ r ≤ ((samplingSubgroup e pool hqN hd
      (fun p => pulledGraph (h p) (z p))).map γ.toAddMonoidHom ⊔
        (integralSolutions F).toAddSubgroup.map (reduceIntegral N)).index := by
  refine complementEvent_index pool _ B h ρ r g z he _ _ (fun p => residueMap κ (hd p))
    (fun p => residueMap_surjective κ (hd p)) ?_ (reduceIntegral_mem pool hd F) y hy hp
  intro p v hv
  obtain ⟨u,hu,rfl⟩ := hv
  exact ⟨_,(samplingSubgroup_mem e pool hqN hd _ u).mp hu |>.2 p,(hγ p u).symm⟩

end Q484.Stopping
