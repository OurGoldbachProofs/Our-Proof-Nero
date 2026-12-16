import Q484.MovingCompare.LatticeRetract
import Q484.MovingCompare.LatticeModulo
import Q484.MovingCompare.LatticeMap

namespace Q484.MovingCompare
open Q484.Stopping Q484.Criterion Q484.Compression
open scoped Classical
set_option maxHeartbeats 2000000

theorem lattice_registers {ι : Type} [Fintype ι] {N w m : ℕ} [NeZero N]
    (S : AddSubgroup (ι → ZMod N)) (hm : S.index = m)
    {W : Submodule ℚ (ι → ℚ)} (v : Module.Basis (Fin w) ℤ (lattice W)) :
    let f := latticeMap N v
    let T := (S ⊓ f.range).comap S.subtype
    let idx := (S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index
    m * Nat.card (S.comap f) = idx * N ^ Fintype.card (Fin w) ∧
    Nat.card (S ⧸ T) * (idx * N ^ w) = N ^ Fintype.card ι ∧
    ∃ r : (ι → ZMod N) →+ (Fin w → ZMod N), Function.LeftInverse r f ∧
    ∃ e : S ≃ (S ⧸ T) × (S.comap f), ∀ x : S,
      r x.val = r (cosetRep T (e x).1).val + (e x).2.val := by
  intro f T idx
  obtain ⟨p,hp⟩ := lattice_retract W
  obtain ⟨r,hr⟩ := lattice_modulo N p hp v
  have hi : Function.LeftInverse r f := hr
  obtain ⟨_,hcard,hfreq,he⟩ := frequencyRegisters S f r hi hm (lattice_budget S v)
  have hd : (S ⊔ f.range).index = idx := by
    unfold f idx
    rw [latticeMap_range]
  have hg : Nat.card (ι → ZMod N) = N ^ Fintype.card ι := by
    rw [Nat.card_fun,Nat.card_eq_fintype_card,ZMod.card,Nat.card_eq_fintype_card]
  rw [hd] at hcard
  refine ⟨hcard,?_,r,hi,he⟩
  rw [← hd,← hg]
  exact hfreq

end Q484.MovingCompare

